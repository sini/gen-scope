{
  lib,
  genScope,
  genGraph,
  ...
}:
let
  # A FLAT kind vocabulary: names, and no order between them, so no kind expands into another.
  # These fixtures declare types and never spawn, which is exactly what an empty `below` says.
  flatKinds = names: genScope.mkKinds (map (name: genScope.mkKind { } name) names);

  # Basic build
  basic = genScope.mkRoots {
    kinds = flatKinds [
      "host"
      "user"
      "library"
    ];
    parentGraph = genScope.graph.edge {
      from = "child";
      to = "parent";
    };
    importGraph = genScope.graph.edge {
      from = "child";
      to = "lib";
    };
    decls = {
      parent = {
        x = 1;
      };
      child = {
        y = 2;
      };
      lib = {
        z = 3;
      };
    };
    kindById = {
      parent = "host";
      child = "user";
      lib = "library";
    };
  };

  # No edges (vertices declared via parentGraph)
  noEdges = genScope.mkRoots {
    kinds = flatKinds [ "x" ];
    parentGraph = genScope.graph.nodes [
      "a"
      "b"
    ];
    importGraph = genScope.graph.empty;
    decls = {
      a = {
        val = 1;
      };
      b = {
        val = 2;
      };
    };
    kindById = {
      a = "x";
    };
  };

  # ── THE RESERVED-LABEL FIXTURE ──
  # One shape, four readings: both privileged relations are supplied EXPLICITLY, so a caller label
  # that reached them would be observable as a changed `parent` or a changed `I` edge set rather than
  # as an absence. `collide` varies only the label the caller offers.
  collide =
    label:
    genScope.mkRoots {
      parentGraph = genScope.graph.edge {
        from = "a";
        to = "root";
      };
      importGraph = genScope.graph.edge {
        from = "a";
        to = "lib1";
      };
      edgeGraphs = [
        {
          label = label;
          graph = genScope.graph.edge {
            from = "a";
            to = "HIJACKED";
          };
        }
      ];
    };

  # Multiple import edges
  multiImport = genScope.mkRoots {
    parentGraph = genScope.graph.empty;
    importGraph = genScope.graph.overlays [
      (genScope.graph.edge {
        from = "a";
        to = "b";
      })
      (genScope.graph.edge {
        from = "a";
        to = "c";
      })
    ];
    decls = {
      a = { };
      b = { };
      c = { };
    };
    kindById = { };
  };

  # ── G5 FIXTURES (den-hoag-pn626): legitimate `decls`, read under both node constructors ──
  # The non-set refusal admits every attribute set and is demand-local, so none of these readings
  # changes: each cell reads the same value under `mkRoots`' plain constructor and the one carrying
  # `kindValue`.
  nonSet = import ./_fixtures/non-set-decls.nix { inherit genScope genGraph; };
  inherit (nonSet) both dig R;
  edge = from: to: genScope.graph.edge { inherit from to; };
  same = v: both (_: v);
in
{
  flake.tests."build-nodes" = {
    test-output-has-all-vertices = {
      expr = builtins.sort builtins.lessThan (builtins.attrNames basic.nodes);
      expected = [
        "child"
        "lib"
        "parent"
      ];
    };

    test-node-shape-id = {
      expr = basic.nodes.parent.id;
      expected = "parent";
    };

    test-node-shape-type = {
      expr = basic.nodes.parent.kind;
      expected = "host";
    };

    test-node-shape-parent = {
      expr = basic.nodes.child.parent;
      expected = "parent";
    };

    test-node-shape-null-parent = {
      expr = basic.nodes.parent.parent;
      expected = null;
    };

    test-node-decls-present = {
      expr = basic.nodes.parent.decls.x;
      expected = 1;
    };

    test-edges-I-populated = {
      expr = basic.nodes.child.labelledEdges.I;
      expected = [ "lib" ];
    };

    test-edges-I-empty-for-root = {
      expr = basic.nodes.parent.labelledEdges.I or [ ];
      expected = [ ];
    };

    test-type-null-when-unset = {
      expr = noEdges.nodes.b.kind;
      expected = null;
    };

    test-no-parent-when-no-P-edge = {
      expr = noEdges.nodes.a.parent;
      expected = null;
    };

    test-multiple-imports = {
      expr = builtins.sort builtins.lessThan multiImport.nodes.a.labelledEdges.I;
      expected = [
        "b"
        "c"
      ];
    };

    test-multiple-parent-edges-strict-throws = {
      # strict=true (default): P partial function violation throws eagerly
      expr =
        !(builtins.tryEval (
          genScope.mkRoots {
            parentGraph = genScope.graph.overlays [
              (genScope.graph.edge {
                from = "x";
                to = "a";
              })
              (genScope.graph.edge {
                from = "x";
                to = "b";
              })
            ];
          }
        )).success;
      expected = true;
    };

    test-multiple-parent-edges-lazy-deferred = {
      # strict=false: throws only when conflicting node's parent is accessed
      expr =
        let
          nodes = genScope.mkRoots {
            strict = false;
            parentGraph = genScope.graph.overlays [
              (genScope.graph.edge {
                from = "x";
                to = "a";
              })
              (genScope.graph.edge {
                from = "x";
                to = "b";
              })
            ];
          };
        in
        (builtins.tryEval (builtins.attrNames nodes.nodes)).success;
      expected = true;
    };

    test-decls-default-empty = {
      expr = basic.nodes.lib.decls;
      expected = {
        z = 3;
      };
    };

    # ── THE RESERVED LABELS ──
    # `P` and `I` name the constructor's own relations, and the caller's `edgeGraphs` merges LAST, so
    # a caller offering either one used to replace the argument it passed in the same call with no
    # diagnostic. The refusal is asserted here as a BOOLEAN and its text in `../tests-error.nix`,
    # where `expectedError` can read what it says: `tryEval` discards a throw's message.
    #
    # The two control cells are the other half of these two. A refusal cell alone passes over a
    # construction that refuses everything, and a fixture whose privileged relations never reached the
    # node would show no hijack to refuse: `M` is an ordinary caller label carrying the SAME edge, and
    # it leaves `parent` and the `I` set exactly as the arguments declared them.
    test-control-an-ordinary-label-leaves-parent-alone = {
      expr = (collide "M").nodes.a.parent;
      expected = "root";
    };

    test-control-an-ordinary-label-leaves-the-I-edges-alone = {
      expr = (collide "M").nodes.a.labelledEdges.I;
      expected = [ "lib1" ];
    };

    test-reserved-label-P-is-refused = {
      expr = !(builtins.tryEval (collide "P")).success;
      expected = true;
    };

    test-reserved-label-I-is-refused = {
      expr = !(builtins.tryEval (collide "I")).success;
      expected = true;
    };

    test-custom-edge-graphs =
      let
        custom = genScope.mkRoots {
          parentGraph = genScope.graph.empty;
          importGraph = genScope.graph.empty;
          edgeGraphs = [
            {
              label = "D";
              graph = genScope.graph.edge {
                from = "a";
                to = "b";
              };
            }
          ];
          decls = {
            a = { };
            b = { };
          };
          kindById = { };
        };
      in
      {
        expr = custom.nodes.a.labelledEdges.D;
        expected = [ "b" ];
      };

    # ── NODE KINDS REGISTER, AND BOTH DIRECTIONS OF THE ABSENCE ARE REFUSED ──
    # `kind` was `kindById.${id} or null` with nothing behind it: any spelling was a kind and the kind
    # set grew as freely as the node set. The rule that replaces it is total in BOTH directions, and
    # that is the half a defaulted version would get wrong — declaring kinds with no registry is
    # just as much an undeclared vocabulary as declaring one the registry does not carry. WHICH of
    # the two refused is a claim about the message and is asserted in `../tests-error.nix`.
    test-types-without-a-registry-are-refused = {
      expr = builtins.tryEval (
        builtins.deepSeq
          (genScope.mkRoots {
            parentGraph = genScope.graph.node "n";
            kindById.n = "host";
          }).nodes
          null
      );
      expected = {
        success = false;
        value = false;
      };
    };
    test-a-type-the-registry-does-not-carry-is-refused = {
      expr = builtins.tryEval (
        builtins.deepSeq
          (genScope.mkRoots {
            parentGraph = genScope.graph.node "n";
            kinds = flatKinds [ "host" ];
            kindById.n = "gost";
          }).nodes
          null
      );
      expected = {
        success = false;
        value = false;
      };
    };
    # THE TWO CONTROLS, and they are what stop the pair above from passing against a constructor
    # that refuses every `types` it is handed: a registered spelling builds, and a caller declaring
    # NO kinds at all is untouched — there is no kind to be unregistered, and the order over an
    # empty vocabulary is trivially well founded.
    test-control-a-registered-type-builds = {
      expr =
        (genScope.mkRoots {
          parentGraph = genScope.graph.node "n";
          kinds = flatKinds [ "host" ];
          kindById.n = "host";
        }).nodes.n.kind;
      expected = "host";
    };
    test-control-declaring-no-types-needs-no-registry = {
      expr = (genScope.mkRoots { parentGraph = genScope.graph.node "n"; }).nodes.n.kind;
      expected = null;
    };

    # ── MULTI-PARENT ATTACHMENT: `mintAttachmentId` / `parseParent` ──
    # `parentIndex`'s own refusal above (`test-multiple-parent-edges-strict-throws`, O9) recommends
    # minting a distinct `@`-suffixed id per parent; these cells are the convention it names,
    # shipped. `ci/tests-error.nix`'s `multi-parent-attachment-refusals` carries the message text
    # for the boolean doors below (O5-O7).

    # O1 — both functions are on the exported surface, alongside the pre-existing constructor.
    test-O1-mintAttachmentId-is-exported = {
      expr = builtins.isFunction genScope.mintAttachmentId;
      expected = true;
    };
    test-O1-parseParent-is-exported = {
      expr = builtins.isFunction genScope.parseParent;
      expected = true;
    };
    test-O1-control-mkRoots-is-still-exported = {
      expr = lib.isFunction genScope.mkRoots; # a door: a functor, which `builtins.isFunction` does not read
      expected = true;
    };

    # O2 — round trip, ordinary case.
    test-O2-mintAttachmentId-round-trips-an-ordinary-attachment = {
      expr =
        let
          minted = genScope.mintAttachmentId "shared" [ "p1" "p2" ] "p2";
        in
        {
          inherit minted;
          parsedBack = genScope.parseParent minted;
        };
      expected = {
        minted = "shared@p2";
        parsedBack = "p2";
      };
    };

    # O3 — the load-bearing "no hidden fork" oracle: a parent id that itself contains '@' (chained
    # attachment) round-trips correctly, because the split takes everything after the FIRST '@'.
    test-O3-parseParent-round-trips-a-parent-that-itself-contains-at = {
      expr =
        let
          minted = genScope.mintAttachmentId "shared" [ "p@q" "other" ] "p@q";
        in
        {
          inherit minted;
          parsedBack = genScope.parseParent minted;
        };
      expected = {
        minted = "shared@p@q";
        parsedBack = "p@q";
      };
    };

    # O4 — id stability: a single-parent bareId is returned unchanged, and parses back to `null`
    # (no shortcut encoded — `node.parent` is already authoritative for it).
    test-O4-single-parent-bareId-is-returned-unchanged = {
      expr =
        let
          minted = genScope.mintAttachmentId "solo" [ "onlyparent" ] "onlyparent";
        in
        {
          minted = minted;
          parsedBack = genScope.parseParent minted;
        };
      expected = {
        minted = "solo";
        parsedBack = null;
      };
    };
    test-O4-a-bare-root-id-parses-to-null = {
      expr = genScope.parseParent "shaft1";
      expected = null;
    };

    # O5-O7 — THAT each door fires. WHICH one, and its exact text, is in `tests-error.nix`.
    test-O5-door-bareId-with-at-refuses = {
      expr = !(builtins.tryEval (genScope.mintAttachmentId "heddle@x" [ "a" "b" ] "a")).success;
      expected = true;
    };
    test-O6-door-parent-not-in-parents-refuses = {
      expr = !(builtins.tryEval (genScope.mintAttachmentId "heddle" [ "a" "b" ] "c")).success;
      expected = true;
    };
    test-O7-door-non-string-bareId-refuses-catchably = {
      expr = !(builtins.tryEval (genScope.mintAttachmentId { } [ "a" "b" ] "a")).success;
      expected = true;
    };
    test-O7-door-non-string-parseParent-id-refuses-catchably = {
      expr = !(builtins.tryEval (genScope.parseParent { })).success;
      expected = true;
    };

    # O8/O9 — integration: `mkRoots` is UNCHANGED. A pre-multiplied `@`-suffixed id already
    # resolves correctly (O8, a regression oracle on the construction touching nothing in
    # `mkRoots`), and the pre-existing partial-function refusal it composes with is untouched
    # (O9 — see `test-multiple-parent-edges-strict-throws` above, which is that same regression
    # oracle already in this suite).
    test-O8-mkRoots-resolves-ids-minted-by-mintAttachmentId = {
      expr =
        let
          h1 = genScope.mintAttachmentId "heddle" [ "shaft1" "shaft2" ] "shaft1";
          h2 = genScope.mintAttachmentId "heddle" [ "shaft1" "shaft2" ] "shaft2";
          built = genScope.mkRoots {
            parentGraph = genScope.graph.overlays [
              (genScope.graph.edge {
                from = h1;
                to = "shaft1";
              })
              (genScope.graph.edge {
                from = h2;
                to = "shaft2";
              })
            ];
          };
        in
        {
          shaft1Parent = built.nodes.${h1}.parent;
          shaft2Parent = built.nodes.${h2}.parent;
        };
      expected = {
        shaft1Parent = "shaft1";
        shaft2Parent = "shaft2";
      };
    };

    # ── G5 (den-hoag-pn626): no false positive, and no read forced earlier than before ──
    test-G5-an-empty-decls-entry-is-admitted = {
      expr = both (c: dig (R c { decls.n = { }; }).nodes.n.decls);
      expected = same { };
    };
    test-G5-a-nested-decls-entry-is-admitted = {
      expr = both (c: dig (R c { decls.n.a.b.c = 1; }).nodes.n.decls.a.b.c);
      expected = same 1;
    };
    test-G5-a-decls-entry-holding-a-function-is-admitted = {
      expr = both (c: dig ((R c { decls.n.f = x: x + 1; }).nodes.n.decls.f 1));
      expected = same 2;
    };
    test-G5-a-functor-set-entry-is-admitted = {
      expr = both (
        c:
        dig
          (R c {
            decls.n = {
              __functor = _self: x: x;
              v = 2;
            };
          }).nodes.n.decls.v
      );
      expected = same 2;
    };
    test-G5-a-derivation-shaped-entry-is-admitted = {
      expr = both (
        c:
        dig
          (R c {
            decls.n = {
              type = "derivation";
              name = "x";
            };
          }).nodes.n.decls.name
      );
      expected = same "x";
    };
    test-G5-an-absent-entry-reads-as-empty = {
      expr = both (
        c:
        dig
          (R c {
            parentGraph = edge "n" "root";
            decls.n.k = 1;
          }).nodes.root.decls
      );
      expected = same { };
    };
    test-G5-an-empty-decls-formal-is-admitted = {
      expr = both (
        c:
        dig
          (R c {
            parentGraph = edge "n" "root";
            decls = { };
          }).nodeOrder
      );
      expected = same [
        "n"
        "root"
      ];
    };
    test-G5-an-absent-decls-formal-is-admitted = {
      expr = both (c: dig (R c { parentGraph = edge "n" "root"; }).nodeOrder);
      expected = same [
        "n"
        "root"
      ];
    };
    test-G5-decls-beside-declared-edges-are-admitted = {
      expr = both (
        c:
        dig
          (R c {
            edgeGraphs = [
              {
                label = "uses";
                graph = edge "n" "m";
              }
            ];
            decls.n.k = 1;
          }).nodes.n.decls
      );
      expected = same { k = 1; };
    };
    # A bad entry takes down only the read of that entry.
    test-G5-a-bad-entry-leaves-the-vertex-order = {
      expr = both (
        c:
        dig
          (R c {
            decls = {
              n = 5;
              m.k = 1;
            };
          }).nodeOrder
      );
      expected = same [
        "m"
        "n"
      ];
    };
    test-G5-a-bad-entry-leaves-a-sibling-entry = {
      expr = both (
        c:
        dig
          (R c {
            decls = {
              n = 5;
              m.k = 1;
            };
          }).nodes.m.decls.k
      );
      expected = same 1;
    };
    test-G5-a-bad-entry-leaves-its-own-parent = {
      expr = both (
        c:
        dig
          (R c {
            parentGraph = edge "n" "root";
            decls.n = 5;
          }).nodes.n.parent
      );
      expected = same "root";
    };
    test-G5-a-bad-entry-leaves-its-record-keys = {
      expr = both (c: dig (builtins.attrNames (R c { decls.n = 5; }).nodes.n));
      expected = {
        plain = [
          "decls"
          "id"
          "kind"
          "labelledEdges"
          "parent"
        ];
        kv = [
          "decls"
          "id"
          "kind"
          "kindValue"
          "labelledEdges"
          "parent"
        ];
      };
    };
    # A throwing entry is the caller's mandatory-option idiom: it fires when read, and only then.
    test-G5-a-throwing-entry-nobody-reads-is-never-forced = {
      expr = both (
        c:
        dig
          (R c {
            decls = {
              n = throw "unset-n";
              m.k = 1;
            };
          }).nodes.m.decls.k
      );
      expected = same 1;
    };
    test-G5-a-throwing-entry-throws-when-read = {
      expr = both (c: dig (R c { decls.n = throw "unset-n"; }).nodes.n.decls);
      expected = same "REFUSED";
    };
    # The instrument's own controls: a good read answers, and a plain throw reads `REFUSED`.
    test-G5-control-a-good-entry-answers = {
      expr = both (c: dig (R c { decls.n.k = 7; }).nodes.n.decls.k);
      expected = same 7;
    };
    test-G5-control-a-plain-throw-reads-refused = {
      expr = dig (throw "control");
      expected = "REFUSED";
    };
  };
}
