{ lib, genScope, ... }:
let
  inherit (genScope)
    shadow
    resolve
    inherit'
    inheritAll
    inheritSet
    ;

  # Build an eval over a parent chain/tree with ONE attribute under test, then read it.
  # Mirrors the inline fixtures below; shared only by the inheritSet cases.
  readAttr =
    {
      parentGraph,
      decls,
      attrName,
      attr,
      id,
    }:
    let
      roots = genScope.mkRoots { inherit parentGraph decls; };
      result =
        genScope.eval
          {
            parseParent = i: (roots.nodes.${i} or { parent = null; }).parent;
          }
          {
            children = _self: i: lib.filterAttrs (_: n: n.parent == i) roots.nodes;
            imports = _self: _i: [ ];
            marks = _: _: [ ];
            ${attrName} = attr;
          }
          roots;
    in
    result.get id attrName;

  # The retired D < I < P selector's cells, read through the calculus: `c` declares the local value,
  # `m` (which `c` imports) the imported one and `p` (`c`'s parent) the inherited one. The selection
  # is `neron.order` under mode "visible", and the answer is the group's `single`.
  selected =
    {
      local ? null,
      imported ? null,
      inherited ? null,
      order ? genScope.neron.order,
    }:
    let
      roots = genScope.mkRoots {
        parentGraph = genScope.graph.overlays [
          (genScope.graph.edge {
            from = "c";
            to = "p";
          })
          (genScope.graph.node "m")
        ];
        importGraph = genScope.graph.edge {
          from = "c";
          to = "m";
        };
        decls = {
          c.x = local;
          m.x = imported;
          p.x = inherited;
        };
      };
      ev =
        genScope.eval
          {
            parseParent = i: (roots.nodes.${i} or { parent = null; }).parent;
          }
          {
            children = _self: i: lib.filterAttrs (_: n: n.parent == i) roots.nodes;
            imports = self: i: (self.node i).labelledEdges.I or [ ];
            marks = _: _: [ ];
          }
          roots;
    in
    (resolve (
      genScope.neron
      // {
        mode = "visible";
        inherit order;
        dataFilter = n: n.decls.x or null;
        groupBy = _: "x";
      }
    ) ev "c").single
      "x";
in
{
  flake.tests."resolve" = {
    test-spawned-circular-edge-without-quotient-serves = {
      expr = import ../retained-circular.nix genScope false;
      expected = [ 2 ];
    };

    test-spawned-visits-retain-their-own-reader =
      let
        f = import ../retained-reader.nix genScope;
      in
      {
        expr = {
          inherit (f)
            narrow
            wide
            direct
            sibling
            multi
            overlay
            replaced
            ;
        };
        expected = {
          narrow = [ "r" ];
          wide = [
            "r"
            "d"
            "other"
          ];
          direct = [
            1
            2
          ];
          sibling = [ 2 ];
          multi = [
            1
            2
          ];
          overlay = [ 2 ];
          replaced = [ 5 ];
        };
      };

    test-shadow-inner-wins = {
      expr = shadow {
        inner = {
          a = 1;
          b = 2;
        };
        outer = {
          a = 99;
          c = 3;
        };
      };
      expected = {
        a = 1;
        b = 2;
        c = 3;
      };
    };

    test-shadow-disjoint = {
      expr = shadow {
        inner = {
          x = 1;
        };
        outer = {
          y = 2;
        };
      };
      expected = {
        x = 1;
        y = 2;
      };
    };

    test-shadow-identical = {
      expr = shadow {
        inner = {
          a = 1;
        };
        outer = {
          a = 1;
        };
      };
      expected = {
        a = 1;
      };
    };

    test-shadow-empty-inner = {
      expr = shadow {
        inner = { };
        outer = {
          a = 1;
        };
      };
      expected = {
        a = 1;
      };
    };

    test-shadow-empty-outer = {
      expr = shadow {
        inner = {
          a = 1;
        };
        outer = { };
      };
      expected = {
        a = 1;
      };
    };

    test-resolve-local-wins = {
      expr = selected {
        local = "L";
        imported = "I";
        inherited = "P";
      };
      expected = "L";
    };

    test-resolve-imported-wins-over-inherited = {
      expr = selected {
        imported = "I";
        inherited = "P";
      };
      expected = "I";
    };

    test-resolve-inherited-fallback = {
      expr = selected {
        inherited = "P";
      };
      expected = "P";
    };

    test-resolve-all-null = {
      expr = selected { };
      expected = null;
    };

    test-resolve-specificity-override = {
      # The retired selector's `localShadowsImport = false` row as an order: `imports` < `$` <
      # `parent`, through an empty middle rank.
      expr = selected {
        imported = "I";
        inherited = "P";
        order = genScope.labelOrder {
          alphabet = [
            "parent"
            "imports"
          ];
          layers = [
            [ "imports" ]
            [ ]
            [ "parent" ]
          ];
          endOfPath = 1;
        };
      };
      expected = "I";
    };

    test-inherit-walks-parent =
      let
        roots = genScope.mkRoots {
          parentGraph = genScope.graph.edge {
            from = "child";
            to = "parent";
          };
          importGraph = genScope.graph.empty;
          decls = {
            parent = {
              val = "found";
            };
            child = { };
          };
          kindById = { };
        };
        result =
          genScope.eval
            {
              parseParent = id: (roots.nodes.${id} or { parent = null; }).parent;
            }
            {
              children = self: id: lib.filterAttrs (_: n: n.parent == id) roots.nodes;
              imports = self: id: [ ];
              marks = _: _: [ ];
              resolved-val = inherit' { } (node: node.decls.val or null);
            }
            roots;
      in
      {
        expr = result.get "child" "resolved-val";
        expected = "found";
      };

    test-inherit-stops-at-first =
      let
        roots = genScope.mkRoots {
          parentGraph = genScope.graph.overlays [
            (genScope.graph.edge {
              from = "c";
              to = "b";
            })
            (genScope.graph.edge {
              from = "b";
              to = "a";
            })
          ];
          importGraph = genScope.graph.empty;
          decls = {
            a = {
              val = "root";
            };
            b = {
              val = "mid";
            };
            c = { };
          };
          kindById = { };
        };
        result =
          genScope.eval
            {
              parseParent = id: (roots.nodes.${id} or { parent = null; }).parent;
            }
            {
              children = self: id: lib.filterAttrs (_: n: n.parent == id) roots.nodes;
              imports = self: id: [ ];
              marks = _: _: [ ];
              resolved-val = inherit' { } (node: node.decls.val or null);
            }
            roots;
      in
      {
        expr = result.get "c" "resolved-val";
        expected = "mid";
      };

    test-inheritAll-accumulates =
      let
        roots = genScope.mkRoots {
          parentGraph = genScope.graph.overlays [
            (genScope.graph.edge {
              from = "c";
              to = "b";
            })
            (genScope.graph.edge {
              from = "b";
              to = "a";
            })
          ];
          importGraph = genScope.graph.empty;
          decls = {
            a = {
              tags = [ "root" ];
            };
            b = {
              tags = [ "mid" ];
            };
            c = {
              tags = [ "leaf" ];
            };
          };
          kindById = { };
        };
        result =
          genScope.eval
            {
              parseParent = id: (roots.nodes.${id} or { parent = null; }).parent;
            }
            {
              children = self: id: lib.filterAttrs (_: n: n.parent == id) roots.nodes;
              imports = self: id: [ ];
              marks = _: _: [ ];
              all-tags = inheritAll { } (node: node.decls.tags or null);
            }
            roots;
      in
      {
        expr = result.get "c" "all-tags";
        expected = [
          "leaf"
          "mid"
          "root"
        ];
      };

    # ── THE ARM OF `inheritAll` THAT NOTHING PINNED ──
    # The parent walk was a level-at-a-time recursion carrying a `_visited` attrset rebuilt with
    # `//`; it is a resolution now (`parent*`, mode "reachable"). The cell below covers behaviour the
    # 895 did not reach, and its value was derived by running the PRIOR implementation and the
    # replacement side by side rather than by reading either one. Its sibling, the cycle cell, is a
    # refusal (D9): `tests-error.nix`'s `walks-through-resolve`.

    # A SUPPLIED `combine` FOLDS RIGHT — `combine local (combine parent (combine grandparent …))` —
    # and the association is the assertion, not the membership. The recursion got it from its own
    # shape; the replacement walks the chain first and has to fold back over it, and Nix publishes
    # no right fold. `bracket` is deliberately NON-ASSOCIATIVE so a left fold over the same three
    # segments yields `[ "<" "<" "L" "M" ">" "R" ">" ]` and fails here. This cell also guards the
    # `combine ? null` sentinel from the other side: if the supplied arm stopped being reached, the
    # brackets would vanish entirely.
    test-inheritAll-supplied-combine-folds-right = {
      expr = readAttr {
        parentGraph = genScope.graph.overlays [
          (genScope.graph.edge {
            from = "leaf";
            to = "mid";
          })
          (genScope.graph.edge {
            from = "mid";
            to = "root";
          })
        ];
        decls = {
          leaf.supp = [ "L" ];
          mid.supp = [ "M" ];
          root.supp = [ "R" ];
        };
        attrName = "all-supp";
        attr = inheritAll {
          combine = a: b: [ "<" ] ++ a ++ b ++ [ ">" ];
        } (node: node.decls.supp or null);
        id = "leaf";
      };
      expected = [
        "<"
        "L"
        "<"
        "M"
        "R"
        ">"
        ">"
      ];
    };

    # inheritSet: set-discipline sibling of inheritAll — self ∪ ancestors, deduped.

    # Leaf sees every ancestor's contribution, unioned nearest-first with duplicates
    # removed (b re-declares "p1", already contributed by a — it appears once).
    test-inheritSet-accumulates-deduped = {
      expr = readAttr {
        parentGraph = genScope.graph.overlays [
          (genScope.graph.edge {
            from = "c";
            to = "b";
          })
          (genScope.graph.edge {
            from = "b";
            to = "a";
          })
        ];
        decls = {
          a.supp = [ "p1" ];
          b.supp = [
            "p2"
            "p1"
          ];
          c.supp = [ "p3" ];
        };
        attrName = "supp-set";
        attr = inheritSet { } (node: node.decls.supp or null);
        id = "c";
      };
      expected = [
        "p3"
        "p2"
        "p1"
      ];
    };

    # Where inheritAll keeps the duplicate (ordered-list discipline), inheritSet drops
    # it (set discipline). Same fixture, both attributes, side by side.
    test-inheritSet-dedups-what-inheritAll-keeps = {
      expr =
        let
          parentGraph = genScope.graph.overlays [
            (genScope.graph.edge {
              from = "c";
              to = "b";
            })
            (genScope.graph.edge {
              from = "b";
              to = "a";
            })
          ];
          decls = {
            a.supp = [ "p1" ];
            b.supp = [
              "p2"
              "p1"
            ];
            c.supp = [ "p3" ];
          };
          extract = node: node.decls.supp or null;
        in
        {
          viaAll = readAttr {
            inherit parentGraph decls;
            attrName = "all";
            attr = inheritAll { } extract;
            id = "c";
          };
          viaSet = readAttr {
            inherit parentGraph decls;
            attrName = "set";
            attr = inheritSet { } extract;
            id = "c";
          };
        };
      expected = {
        viaAll = [
          "p3"
          "p2"
          "p1"
          "p1"
        ];
        viaSet = [
          "p3"
          "p2"
          "p1"
        ];
      };
    };

    # Siblings are isolated: c2 accumulates only b and a, never c1's contribution.
    test-inheritSet-siblings-isolated = {
      expr = readAttr {
        parentGraph = genScope.graph.overlays [
          (genScope.graph.edge {
            from = "c1";
            to = "b";
          })
          (genScope.graph.edge {
            from = "c2";
            to = "b";
          })
          (genScope.graph.edge {
            from = "b";
            to = "a";
          })
        ];
        decls = {
          a.supp = [ "pa" ];
          b.supp = [ "pb" ];
          c1.supp = [ "pc1" ];
          c2.supp = [ ];
        };
        attrName = "supp-set";
        attr = inheritSet { } (node: node.decls.supp or null);
        id = "c2";
      };
      expected = [
        "pb"
        "pa"
      ];
    };

    # A root's set is its OWN contribution only, deduped within the node.
    test-inheritSet-root-own-deduped = {
      expr = readAttr {
        parentGraph = genScope.graph.node "a";
        decls = {
          a.supp = [
            "x"
            "x"
            "y"
          ];
        };
        attrName = "supp-set";
        attr = inheritSet { } (node: node.decls.supp or null);
        id = "a";
      };
      expected = [
        "x"
        "y"
      ];
    };

    # Demand-laziness: an off-path sibling whose extract THROWS is never forced when
    # accumulating a different branch (the walk touches only the parent chain).
    test-inheritSet-lazy-skips-offpath = {
      expr = readAttr {
        parentGraph = genScope.graph.overlays [
          (genScope.graph.edge {
            from = "c";
            to = "b";
          })
          (genScope.graph.edge {
            from = "b";
            to = "a";
          })
          (genScope.graph.edge {
            from = "d";
            to = "a";
          })
        ];
        decls = {
          a.supp = [ "pa" ];
          b.supp = [ "pb" ];
          c.supp = [ "pc" ];
          d.supp = throw "off-path node must not be forced";
        };
        attrName = "supp-set";
        attr = inheritSet { } (node: node.decls.supp or null);
        id = "c";
      };
      expected = [
        "pc"
        "pb"
        "pa"
      ];
    };

    # Custom element equality: dedup by first character collapses "a1"/"a2" to the
    # nearest ("a2"); exercises the optional `eq` (Sloane circular/subtypeOf idiom).
    test-inheritSet-custom-eq = {
      expr = readAttr {
        parentGraph = genScope.graph.overlays [
          (genScope.graph.edge {
            from = "c";
            to = "b";
          })
          (genScope.graph.edge {
            from = "b";
            to = "a";
          })
        ];
        decls = {
          a.supp = [ "a1" ];
          b.supp = [ "a2" ];
          c.supp = [ "c1" ];
        };
        attrName = "supp-set";
        attr = inheritSet {
          eq = x: y: builtins.substring 0 1 x == builtins.substring 0 1 y;
        } (node: node.decls.supp or null);
        id = "c";
      };
      expected = [
        "c1"
        "a2"
      ];
    };

    # No contributions anywhere along the chain ⇒ empty set.
    test-inheritSet-empty = {
      expr = readAttr {
        parentGraph = genScope.graph.edge {
          from = "b";
          to = "a";
        };
        decls = {
          a = { };
          b = { };
        };
        attrName = "supp-set";
        attr = inheritSet { } (node: node.decls.supp or null);
        id = "b";
      };
      expected = [ ];
    };

    # Default `eq` (omitted) absorbs later twins' store-path string contexts onto the first
    # occurrence in both orderings and across ancestor chains while keeping nearest-first order.
    test-inheritSet-default-eq-absorbs-string-context-both-orders = {
      expr =
        let
          mkFod =
            tag:
            builtins.derivation {
              name = "inheritset-ctx-${tag}";
              system = "x86_64-linux";
              builder = "/bin/sh";
              args = [
                "-c"
                "echo ${tag} > $out"
              ];
              outputHashMode = "flat";
              outputHashAlgo = "sha256";
              outputHash = builtins.hashString "sha256" "inheritset-ctx-payload";
            };
          fod1 = mkFod "1";
          fod2 = mkFod "2";
          plain = "tok";
          ctx1 = (builtins.substring 0 0 fod1.outPath) + "tok";
          ctx2 = (builtins.substring 0 0 fod2.outPath) + "tok";
          ctxN = s: builtins.length (builtins.attrNames (builtins.getContext s));
          node1 = genScope.graph.node "a";
          chain3 = genScope.graph.overlays [
            (genScope.graph.edge {
              from = "c";
              to = "b";
            })
            (genScope.graph.edge {
              from = "b";
              to = "a";
            })
          ];
          rPlainFirst = readAttr {
            parentGraph = node1;
            decls.a.supp = [
              plain
              ctx1
            ];
            attrName = "supp-set";
            attr = inheritSet { } (node: node.decls.supp or null);
            id = "a";
          };
          rCtxFirst = readAttr {
            parentGraph = node1;
            decls.a.supp = [
              ctx1
              plain
            ];
            attrName = "supp-set";
            attr = inheritSet { } (node: node.decls.supp or null);
            id = "a";
          };
          rBothCtx = readAttr {
            parentGraph = node1;
            decls.a.supp = [
              ctx1
              ctx2
            ];
            attrName = "supp-set";
            attr = inheritSet { } (node: node.decls.supp or null);
            id = "a";
          };
          rChain = readAttr {
            parentGraph = chain3;
            decls = {
              c.supp = [
                "p3"
                plain
              ];
              b.supp = [
                "p2"
                ctx1
              ];
              a.supp = [
                "p1"
                ctx2
              ];
            };
            attrName = "supp-set";
            attr = inheritSet { } (node: node.decls.supp or null);
            id = "c";
          };
        in
        {
          plainFirst = {
            eq = rPlainFirst == [ "tok" ];
            ctx = ctxN (builtins.head rPlainFirst);
          };
          ctxFirst = {
            eq = rCtxFirst == [ "tok" ];
            ctx = ctxN (builtins.head rCtxFirst);
          };
          bothCtx = {
            eq = rBothCtx == [ "tok" ];
            ctx = ctxN (builtins.head rBothCtx);
          };
          chain = {
            eq =
              rChain == [
                "p3"
                "tok"
                "p2"
                "p1"
              ];
            tokCtx = ctxN (builtins.elemAt rChain 1);
          };
        };
      expected = {
        plainFirst = {
          eq = true;
          ctx = 1;
        };
        ctxFirst = {
          eq = true;
          ctx = 1;
        };
        bothCtx = {
          eq = true;
          ctx = 2;
        };
        chain = {
          eq = true;
          tokCtx = 2;
        };
      };
    };

    # Text-keyed string grouping handles empty strings and unusual attribute names with context.
    test-inheritSet-default-eq-empty-and-unusual-string-keys = {
      expr =
        let
          fod = builtins.derivation {
            name = "inheritset-unusual-key";
            system = "x86_64-linux";
            builder = "/bin/sh";
            args = [
              "-c"
              "echo u > $out"
            ];
            outputHashMode = "flat";
            outputHashAlgo = "sha256";
            outputHash = builtins.hashString "sha256" "inheritset-unusual-payload";
          };
          withCtx = s: (builtins.substring 0 0 fod.outPath) + s;
          r = readAttr {
            parentGraph = genScope.graph.node "a";
            decls.a.supp = [
              ""
              "__proto__"
              "a.b"
              "\n"
              (withCtx "")
              (withCtx "__proto__")
              (withCtx "a.b")
              (withCtx "\n")
            ];
            attrName = "supp-set";
            attr = inheritSet { } (node: node.decls.supp or null);
            id = "a";
          };
        in
        {
          eq =
            r == [
              ""
              "__proto__"
              "a.b"
              "\n"
            ];
          hasCtx = map builtins.hasContext r;
        };
      expected = {
        eq = true;
        hasCtx = [
          true
          true
          true
          true
        ];
      };
    };

    # Mixed types, coercible records with siblings, and pointer-shared cycles keep nearest-first
    # order and default `==` semantics without walking non-strings.
    test-inheritSet-default-eq-mixed-types-and-cycle-preserved = {
      expr =
        let
          fod = builtins.derivation {
            name = "inheritset-mixed";
            system = "x86_64-linux";
            builder = "/bin/sh";
            args = [
              "-c"
              "echo m > $out"
            ];
            outputHashMode = "flat";
            outputHashAlgo = "sha256";
            outputHash = builtins.hashString "sha256" "inheritset-mixed-payload";
          };
          ctxTok = (builtins.substring 0 0 fod.outPath) + "tok";
          coerc = {
            __toString = s: s.name;
            name = "coerc";
            extra = 1;
          };
          sharedCycle = {
            self = sharedCycle;
            tag = 7;
          };
          rMixed = readAttr {
            parentGraph = genScope.graph.node "a";
            decls.a.supp = [
              1
              "tok"
              true
              null
              { k = 1; }
              [
                1
                2
              ]
              1
              ctxTok
              { k = 1; }
              [
                1
                2
              ]
              coerc
              coerc
            ];
            attrName = "supp-set";
            attr = inheritSet { } (node: node.decls.supp or null);
            id = "a";
          };
          rCycle = readAttr {
            parentGraph = genScope.graph.node "a";
            decls.a.supp = [
              sharedCycle
              sharedCycle
            ];
            attrName = "supp-set";
            attr = inheritSet { } (node: node.decls.supp or null);
            id = "a";
          };
        in
        {
          mixedLen = builtins.length rMixed;
          mixedHead = builtins.head rMixed;
          tokCtx = builtins.hasContext (builtins.elemAt rMixed 1);
          lastExtra = (builtins.elemAt rMixed 6).extra;
          cycleLen = builtins.length rCycle;
          cycleTag = (builtins.head rCycle).self.tag;
        };
      expected = {
        mixedLen = 7;
        mixedHead = 1;
        tokCtx = true;
        lastExtra = 1;
        cycleLen = 1;
        cycleTag = 7;
      };
    };

    # Explicitly passed `eq` runs verbatim and attaches no context across custom-equality strings.
    test-inheritSet-custom-eq-does-not-merge-string-context = {
      expr =
        let
          fod = builtins.derivation {
            name = "inheritset-custom-eq";
            system = "x86_64-linux";
            builder = "/bin/sh";
            args = [
              "-c"
              "echo c > $out"
            ];
            outputHashMode = "flat";
            outputHashAlgo = "sha256";
            outputHash = builtins.hashString "sha256" "inheritset-custom-payload";
          };
          ctxA1 = (builtins.substring 0 0 fod.outPath) + "a1";
          r = readAttr {
            parentGraph = genScope.graph.overlays [
              (genScope.graph.edge {
                from = "c";
                to = "b";
              })
              (genScope.graph.edge {
                from = "b";
                to = "a";
              })
            ];
            decls = {
              c.supp = [ "c1" ];
              b.supp = [ "a2" ];
              a.supp = [ ctxA1 ];
            };
            attrName = "supp-set";
            attr = inheritSet {
              eq = x: y: builtins.substring 0 1 x == builtins.substring 0 1 y;
            } (node: node.decls.supp or null);
            id = "c";
          };
        in
        {
          eq =
            r == [
              "c1"
              "a2"
            ];
          a2HasCtx = builtins.hasContext (builtins.elemAt r 1);
        };
      expected = {
        eq = true;
        a2HasCtx = false;
      };
    };

    # Partial-read and laziness controls: singleton throw, distinct attrsets with unread throwing
    # fields, string beside an attrset with an unread throwing field, and custom `eq` skipping rhs.
    test-inheritSet-partial-read-and-laziness-preserved = {
      expr =
        let
          fod = builtins.derivation {
            name = "inheritset-lazy";
            system = "x86_64-linux";
            builder = "/bin/sh";
            args = [
              "-c"
              "echo l > $out"
            ];
            outputHashMode = "flat";
            outputHashAlgo = "sha256";
            outputHash = builtins.hashString "sha256" "inheritset-lazy-payload";
          };
          ctxTok = (builtins.substring 0 0 fod.outPath) + "tok";
          node1 = genScope.graph.node "a";
          rSingleton = readAttr {
            parentGraph = node1;
            decls.a.supp = [ (throw "unread-singleton") ];
            attrName = "supp-set";
            attr = inheritSet { } (node: node.decls.supp or null);
            id = "a";
          };
          rDistinctRecs = readAttr {
            parentGraph = node1;
            decls.a.supp = [
              {
                k = 1;
                bad = throw "unread-field-1";
              }
              {
                k = 2;
                bad = throw "unread-field-2";
              }
            ];
            attrName = "supp-set";
            attr = inheritSet { } (node: node.decls.supp or null);
            id = "a";
          };
          rStrBesideRec = readAttr {
            parentGraph = node1;
            decls.a.supp = [
              "tok"
              { bad = throw "unread-sibling-rec"; }
              ctxTok
            ];
            attrName = "supp-set";
            attr = inheritSet { } (node: node.decls.supp or null);
            id = "a";
          };
          rCustomEqSkipsRhs = readAttr {
            parentGraph = node1;
            decls.a.supp = [
              "ok"
              (throw "unread-custom-rhs")
            ];
            attrName = "supp-set";
            attr = inheritSet { eq = _: _: true; } (node: node.decls.supp or null);
            id = "a";
          };
        in
        {
          singletonLen = builtins.length rSingleton;
          distinctRecsLen = builtins.length rDistinctRecs;
          distinctFirstK = (builtins.head rDistinctRecs).k;
          strBesideLen = builtins.length rStrBesideRec;
          strBesideHead = builtins.head rStrBesideRec;
          strBesideCtx = builtins.hasContext (builtins.head rStrBesideRec);
          customEq = rCustomEqSkipsRhs;
        };
      expected = {
        singletonLen = 1;
        distinctRecsLen = 2;
        distinctFirstK = 1;
        strBesideLen = 2;
        strBesideHead = "tok";
        strBesideCtx = true;
        customEq = [ "ok" ];
      };
    };
  };
}
