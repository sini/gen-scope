{ lib, genScope, ... }:
let
  # A FLAT kind vocabulary: names, and no order between them, so no kind expands into another.
  # These fixtures declare types and never spawn, which is exactly what an empty `below` says.
  flatKinds = names: genScope.mkKinds (map (name: genScope.mkKind { } name) names);

  # Minimal graph: two roots, a and b
  roots = genScope.mkRoots {
    kinds = flatKinds [
      "host"
      "user"
    ];
    parentGraph = genScope.graph.edge {
      from = "child";
      to = "parent";
    };
    importGraph = genScope.graph.empty;
    decls = {
      parent = {
        x = 1;
        y = 2;
      };
      child = {
        x = 10;
      };
    };
    kindById = {
      parent = "host";
      child = "user";
    };
  };

  result =
    genScope.eval
      {
        parseParent =
          id:
          let
            node = roots.nodes.${id} or null;
          in
          if node != null then node.parent else null;
      }
      {
        children =
          self: id:
          let
            node = self.node id;
          in
          lib.filterAttrs (_: n: n.parent == id) roots.nodes;
        imports = self: id: [ ];
        greeting = self: id: "hello-${id}";
        declX = self: id: (self.node id).decls.x or 0;
      }
      roots;

  # Single root, no children
  singleRoots = genScope.mkRoots {
    kinds = flatKinds [ "host" ];
    parentGraph = genScope.graph.node "solo";
    importGraph = genScope.graph.empty;
    decls = {
      solo = {
        val = 42;
      };
    };
    kindById = {
      solo = "host";
    };
  };

  singleResult = genScope.eval { } {
    children = self: id: { };
    imports = self: id: [ ];
    value = self: id: (self.node id).decls.val or 0;
  } singleRoots;

  # ── THE UNDECLARED CONTAINMENT RELATION VERSUS THE GRAPH THAT HAS NO CHILDREN ──
  # Two different answers that used to be the same one. `chainScope` is a real containment chain
  # (`root` → `a` → `c`); `flatScope` is three unrelated vertices whose declared `children`
  # honestly answers `{ }`. Evaluated under a declared `children` and under none, they give the
  # pair the cells below assert: only the UNDECLARED arm may refuse, and the flat graph — the one
  # whose materialization the undeclared arm used to imitate — must keep answering.
  chainScope = genScope.mkRoots {
    parentGraph = genScope.graph.overlays [
      (genScope.graph.edge {
        from = "a";
        to = "root";
      })
      (genScope.graph.edge {
        from = "c";
        to = "a";
      })
    ];
    decls = {
      root = { };
      a = { };
      c = { };
    };
  };
  flatScope = genScope.mkRoots {
    parentGraph = genScope.graph.overlays [
      (genScope.graph.node "root")
      (genScope.graph.node "a")
      (genScope.graph.node "c")
    ];
    decls = {
      root = { };
      a = { };
      c = { };
    };
  };
  declaredChildren =
    scope: _self: id:
    lib.filterAttrs (_: n: n.parent == id) scope.nodes;

  chainDeclared = genScope.eval { } {
    children = declaredChildren chainScope;
  } chainScope;
  chainUndeclared = genScope.eval { } { } chainScope;
  flatDeclared = genScope.eval { } {
    children = declaredChildren flatScope;
  } flatScope;
in
{
  flake.tests."eval" = {
    test-node-returns-root = {
      expr = (result.node "parent").id;
      expected = "parent";
    };

    test-node-returns-child = {
      expr = (result.node "child").id;
      expected = "child";
    };

    test-node-type = {
      expr = (result.node "parent").kind;
      expected = "host";
    };

    test-node-decls = {
      expr = (result.node "parent").decls.x;
      expected = 1;
    };

    test-get-custom-attr = {
      expr = result.get "parent" "greeting";
      expected = "hello-parent";
    };

    test-get-custom-attr-child = {
      expr = result.get "child" "greeting";
      expected = "hello-child";
    };

    test-get-declX-parent = {
      expr = result.get "parent" "declX";
      expected = 1;
    };

    test-get-declX-child = {
      expr = result.get "child" "declX";
      expected = 10;
    };

    test-children-of-parent = {
      expr = builtins.attrNames (result.get "parent" "children");
      expected = [ "child" ];
    };

    test-children-of-child = {
      expr = builtins.attrNames (result.get "child" "children");
      expected = [ ];
    };

    test-allNodes-keys = {
      expr = builtins.sort builtins.lessThan (builtins.attrNames result.allNodes);
      expected = [
        "child"
        "parent"
      ];
    };

    # `allNodeIds` is `allNodes`' key set in MATERIALIZATION order. Here the walk reaches
    # `child` twice — once as a root in its own right, once by descending from `parent` —
    # and the repeat is dropped first-occurrence-wins, the same rule `listToAttrs` applies
    # when it builds `allNodes`. `mkRoots` makes every vertex a root, so this repeat is
    # the ordinary case rather than a contrived one.
    test-allNodeIds-dedups-repeat-visit = {
      expr = result.allNodeIds;
      expected = [
        "child"
        "parent"
      ];
    };

    # The set invariant that lets a consumer swap one enumeration for the other.
    test-allNodeIds-is-allNodes-key-set = {
      expr = builtins.sort builtins.lessThan result.allNodeIds == builtins.attrNames result.allNodes;
      expected = true;
    };

    test-single-root-allNodeIds = {
      expr = singleResult.allNodeIds;
      expected = [ "solo" ];
    };

    test-single-root-value = {
      expr = singleResult.get "solo" "value";
      expected = 42;
    };

    test-single-root-allNodes = {
      expr = builtins.attrNames singleResult.allNodes;
      expected = [ "solo" ];
    };

    # ── A MATERIALIZATION WITH NO CONTAINMENT RELATION TO WALK REFUSES ──
    # An evaluation declaring no `children` used to descend `{ }` from every node and return the
    # entry points as if they were the tree — a partial answer with nothing marking it partial.
    # The refusal is the message cell `eval-refusals.test-materialization-without-children-…`
    # in `tests-error.nix`; asserted here is that it is a CATCHABLE throw rather than an abort.
    test-materialization-without-a-children-attribute-refuses = {
      expr = (builtins.tryEval (builtins.attrNames (chainUndeclared.subtreeOf "root"))).success;
      expected = false;
    };

    # ★ THE DISCRIMINATING CONTROL, and the reason the cell above is not a blanket refusal. A
    # graph whose nodes GENUINELY have no children answers over its roots and refuses nothing —
    # that is the answer the undeclared arm above used to counterfeit, and the two now differ.
    test-control-a-graph-that-genuinely-has-no-children-still-materializes = {
      expr = {
        all = builtins.sort builtins.lessThan (builtins.attrNames flatDeclared.allNodes);
        subtree = builtins.attrNames (flatDeclared.subtreeOf "root");
      };
      expected = {
        all = [
          "a"
          "c"
          "root"
        ];
        subtree = [ "root" ];
      };
    };

    # The second control: the SAME chain the refusing cell is built on, with `children` declared,
    # descends the whole way. Without it the refusal above would be equally satisfied by a walk
    # that had stopped working.
    test-control-the-same-chain-with-children-declared-descends = {
      expr = builtins.sort builtins.lessThan (builtins.attrNames (chainDeclared.subtreeOf "root"));
      expected = [
        "a"
        "c"
        "root"
      ];
    };

    test-unknown-attr-throws = {
      expr = builtins.tryEval (result.get "parent" "nonexistent");
      expected = {
        success = false;
        value = false;
      };
    };

    test-unreachable-node-throws = {
      expr = builtins.tryEval (result.node "ghost");
      expected = {
        success = false;
        value = false;
      };
    };

    # --- Tier 2 selective materialization ---

    test-subtreeOf = {
      expr =
        let
          # Every node this walk reaches is REGISTERED in the scope, and `children` selects among
          # them by containment. The cell enumerates a two-level tree; MAKING the second level
          # would be growth, and growth leaves through the spawn channel.
          roots = {
            "env:prod" = {
              id = "env:prod";
              kind = "env";
              parent = null;
              decls = { };
            };
            "env:dev" = {
              id = "env:dev";
              kind = "env";
              parent = null;
              decls = { };
            };
            "host:web@env:prod" = {
              id = "host:web@env:prod";
              kind = "host";
              parent = "env:prod";
              decls = { };
            };
            "host:dev-1@env:dev" = {
              id = "host:dev-1@env:dev";
              kind = "host";
              parent = "env:dev";
              decls = { };
            };
          };
          attributes = {
            children = _self: id: lib.filterAttrs (_: n: n.parent == id) roots;
          };
          result = genScope.eval { } attributes {
            nodes = roots;
            # A hand-built scope states its own order at the site.
            nodeOrder = builtins.attrNames roots;
          };
        in
        builtins.sort builtins.lessThan (builtins.attrNames (result.subtreeOf "env:prod"));
      expected = [
        "env:prod"
        "host:web@env:prod"
      ];
    };

    test-nodesOfKind = {
      expr =
        let
          roots = {
            "env:prod" = {
              id = "env:prod";
              kind = "env";
              parent = null;
              decls = { };
            };
            "host:web@env:prod" = {
              id = "host:web@env:prod";
              kind = "host";
              parent = "env:prod";
              decls = { };
            };
            "host:db@env:prod" = {
              id = "host:db@env:prod";
              kind = "host";
              parent = "env:prod";
              decls = { };
            };
          };
          attributes = {
            children = _self: id: lib.filterAttrs (_: n: n.parent == id) roots;
          };
          result = genScope.eval { } attributes {
            nodes = roots;
            # A hand-built scope states its own order at the site.
            nodeOrder = builtins.attrNames roots;
          };
        in
        builtins.sort builtins.lessThan (builtins.attrNames (result.nodesOfKind "host"));
      expected = [
        "host:db@env:prod"
        "host:web@env:prod"
      ];
    };

    test-allNodesWhere = {
      expr =
        let
          roots = {
            "env:prod" = {
              id = "env:prod";
              kind = "env";
              parent = null;
              decls = {
                secure = true;
              };
            };
            "env:dev" = {
              id = "env:dev";
              kind = "env";
              parent = null;
              decls = {
                secure = false;
              };
            };
            "host:web@env:prod" = {
              id = "host:web@env:prod";
              kind = "host";
              parent = "env:prod";
              decls = {
                secure = true;
              };
            };
            "host:dev-1@env:dev" = {
              id = "host:dev-1@env:dev";
              kind = "host";
              parent = "env:dev";
              decls = {
                secure = false;
              };
            };
          };
          attributes = {
            children = _self: id: lib.filterAttrs (_: n: n.parent == id) roots;
          };
          result = genScope.eval { } attributes {
            nodes = roots;
            # A hand-built scope states its own order at the site.
            nodeOrder = builtins.attrNames roots;
          };
        in
        builtins.sort builtins.lessThan (
          builtins.attrNames (result.allNodesWhere (n: n.decls.secure or false))
        );
      expected = [
        "env:prod"
        "host:web@env:prod"
      ];
    };
  };

  # appended inside the same `{ ... }` the module returns, as a sibling of flake.tests."eval"
  #
  # The prior is an EVALUATION, not a result map: every "cached" value below is produced by a
  # second `eval` over the same program, read through its accessor. Membership in a snapshot is
  # gone — what an attribute may be reused for is now the decision's `reusable`.
  flake.tests."eval-warm" =
    let
      mkRoots =
        decls:
        let
          nodes = lib.mapAttrs (id: d: {
            inherit id;
            kind = "t";
            parent = null;
            decls = d;
          }) decls;
        in
        {
          inherit nodes;
          # A hand-built scope has no constructor to carry an order, so it states one here.
          nodeOrder = builtins.attrNames nodes;
        };
      # The same hand-built scope with CONTAINMENT declared. `children` selects among the nodes the
      # scope carries, so a cell that needs more than one level registers every level here and
      # selects, rather than making the lower ones as it reads.
      mkTree =
        parents:
        let
          nodes = lib.mapAttrs (id: p: {
            inherit id;
            kind = "t";
            parent = p;
            decls = { };
          }) parents;
        in
        {
          inherit nodes;
          nodeOrder = builtins.attrNames nodes;
        };
      selectChildren =
        nodes: _self: id:
        lib.filterAttrs (_: n: n.parent == id) nodes;
      poison = {
        children = self: id: { };
        boom = self: id: throw "boom-${id}";
        val = self: id: (self.node id).decls.v or 0;
      };
      # The same program, evaluated with attribute functions that answer with the prior values.
      priorOf = roots: attributes: genScope.eval { } attributes roots;
      allClean =
        names:
        genScope.mkDecision {
          isClean = _: true;
          reusable = _: names;
        };
      nRoots = mkRoots {
        n = {
          v = 5;
        };
      };
    in
    {
      # clean + named reusable ⇒ served from the prior, fn NEVER forced (poison doesn't throw)
      test-warm-serves-clean-no-force = {
        expr =
          (genScope.evalWarm { } {
            scope = nRoots;
            attributes = poison;
            prior = priorOf nRoots (poison // { boom = self: id: "cached"; });
            decision = allClean [ "boom" ];
          }).get
            "n"
            "boom";
        expected = "cached";
      };
      # dirty ⇒ recompute ⇒ poison fn runs ⇒ throws
      test-dirty-recomputes = {
        expr =
          (builtins.tryEval (
            (genScope.evalWarm { } {
              scope = nRoots;
              attributes = poison;
              prior = priorOf nRoots (poison // { boom = self: id: "cached"; });
              decision = genScope.mkDecision {
                isClean = _: false;
                reusable = _: [ "boom" ];
              };
            }).get
              "n"
              "boom"
          )).success;
        expected = false;
      };
      # clean but the decision does not name the attribute ⇒ falls through to fn ⇒ throws
      test-warm-missing-attr-falls-through = {
        expr =
          (builtins.tryEval (
            (genScope.evalWarm { } {
              scope = nRoots;
              attributes = poison;
              prior = priorOf nRoots (poison // { boom = self: id: "cached"; });
              decision = allClean [ ];
            }).get
              "n"
              "boom"
          )).success;
        expected = false;
      };
      # the prior's value is served verbatim (not the fresh computation)
      test-warm-serves-prior-value = {
        expr =
          (genScope.evalWarm { } {
            scope = nRoots;
            attributes = poison;
            prior = priorOf nRoots (poison // { val = self: id: 99; });
            decision = allClean [ "val" ];
          }).get
            "n"
            "val";
        expected = 99;
      };
      # a dirty node reads a clean dep's REUSED value
      test-dirty-reads-clean-dep = {
        expr =
          let
            abRoots = mkRoots {
              a = {
                base = 10;
              };
              b = {
                base = 0;
              };
            };
            attrs = {
              children = self: id: { };
              val = self: id: if id == "b" then (self.get "a" "val") + 1 else (self.node id).decls.base;
            };
          in
          (genScope.evalWarm { } {
            scope = abRoots;
            attributes = attrs;
            prior = priorOf abRoots (attrs // { val = self: id: 99; });
            decision = genScope.mkDecision {
              isClean = id: id == "a";
              reusable = _: [ "val" ];
            };
          }).get
            "b"
            "val";
        expected = 100;
      };
      # children NEVER reused (stale prior children ignored; fresh structure used) — the
      # decision names a structural attribute and the always-recompute branch answers first
      test-children-always-recomputed = {
        expr =
          let
            pRoots = mkTree {
              p = null;
              c = "p";
              elsewhere = null;
            };
            attrs = {
              children = selectChildren pRoots.nodes;
              label = self: id: "fresh-${id}";
            };
            w = genScope.evalWarm { } {
              scope = pRoots;
              attributes = attrs;
              prior = priorOf pRoots (
                attrs
                // {
                  # The stale answer is a DIFFERENT SELECTION over the same registered nodes —
                  # well-typed, plausible, and wrong — which is what makes the always-recompute
                  # branch observable. A selection cannot be made wrong by inventing a node any
                  # more, so it is made wrong by naming the one that is not contained here.
                  children = _self: id: if id == "p" then { inherit (pRoots.nodes) elsewhere; } else { };
                }
              );
              decision = allClean [ "children" ];
            };
          in
          builtins.attrNames (w.get "p" "children");
        expected = [ "c" ];
      };
      # THE IMPORT RELATION IS NEVER SERVED FROM A PRIOR — AND THE CONTROL THAT ARMS THE READING.
      #
      # One construction, run twice over a graph whose import relation CHANGED between passes:
      # the prior answers `n -> old`, the current program answers `n -> new`, and the decision
      # calls the node clean and names the relation reusable. That decision is the plane
      # behaviour that makes a stale serve possible at all, so it is supplied rather than
      # avoided.
      #
      # The two arms differ in ONE thing, the NAME the relation is declared under.
      #
      #   `imports`    — the name the resolver traverses, reserved through the traversal binding
      #                  the classifier reads. The always-recompute branch answers first and the
      #                  reading is the CURRENT relation.
      #   `my-imports` — the same relation, same prior, same decision, under a name outside the
      #                  reserved namespace. It classifies resolutional, the prior is served, and
      #                  the evaluation answers over a STALE IMPORT RELATION: complete,
      #                  well-typed, wrong, and silent.
      #
      # The second arm is what makes the first a reading. A fixture that never reuses anything
      # passes the first arm for a reason that has nothing to do with the partition, and a guard
      # never observed failing is not armed. This is also the residual `structural`'s stated
      # domain names: a relation the substrate cannot recognise by name is a relation it cannot
      # protect.
      test-the-import-relation-is-recomputed-and-the-stale-serve-is-live = {
        expr =
          let
            iRoots = mkRoots {
              n = { };
              old = { };
              new = { };
            };
            attrsUnder = relName: {
              children = self: id: { };
              ${relName} = self: id: if id == "n" then [ "new" ] else [ ];
            };
            priorUnder = relName: {
              children = self: id: { };
              ${relName} = self: id: if id == "n" then [ "old" ] else [ ];
            };
            readUnder =
              relName:
              (genScope.evalWarm { } {
                scope = iRoots;
                attributes = attrsUnder relName;
                prior = priorOf iRoots (priorUnder relName);
                decision = allClean [ relName ];
              }).get
                "n"
                relName;
          in
          {
            reserved = readUnder "imports";
            seeded = readUnder "my-imports";
          };
        expected = {
          reserved = [ "new" ];
          seeded = [ "old" ];
        };
      };
      # a dirty DESCENDANT is reachable through freshly-recomputed structure
      #
      # THE CELL RUNS ON THE SPAWN CHANNEL BECAUSE THAT IS WHERE THE QUESTION STILL HAS CONTENT.
      # `children` selects among registered nodes, and every registered node answers from the root
      # evaluation, so a node reachable ONLY by descending a structural attribute is necessarily a
      # spawned one. Asking this over a selection would be asking whether a root is a root.
      test-dirty-grandchild-reachable = {
        expr =
          let
            spawnKinds = genScope.mkKinds [
              (genScope.mkKind { } "leaf")
              (genScope.mkKind {
                below = [ "leaf" ];
                spawns.leaf.produced = "leaf";
                spawns.leaf.builder = _self: id: {
                  g = {
                    id = "g";
                    parent = id;
                    decls = { };
                  };
                };
              } "host")
            ];
            pRoots = {
              nodes.p = {
                id = "p";
                kind = "host";
                parent = null;
                decls = { };
              };
              nodeOrder = [ "p" ];
              kinds = spawnKinds;
            };
            attrs = {
              children = _self: _id: { };
              label = self: id: "fresh-${id}";
            };
            w = genScope.evalWarm { } {
              scope = pRoots;
              attributes = attrs;
              prior = priorOf pRoots (attrs // { label = self: id: "stale-${id}"; });
              decision = genScope.mkDecision {
                isClean = id: id != "g"; # g dirty, p clean
                reusable = _: [ "label" ];
              };
            };
          in
          w.get "g" "label";
        expected = "fresh-g"; # g recomputed (dirty) AND reachable (structure recomputed, never reused)
      };
      # per-(node,attr) granularity: clean node, attr a reused / attr b recomputed
      test-mixed-warm-cold = {
        expr =
          let
            nnRoots = mkRoots { n = { }; };
            attrs = {
              children = self: id: { };
              a = self: id: "fresh-a";
              b = self: id: "fresh-b";
            };
            w = genScope.evalWarm { } {
              scope = nnRoots;
              attributes = attrs;
              prior = priorOf nnRoots (
                attrs
                // {
                  a = self: id: "cached-a";
                  b = self: id: "cached-b";
                }
              );
              decision = allClean [ "a" ]; # names a, not b
            };
          in
          [
            (w.get "n" "a")
            (w.get "n" "b")
          ];
        expected = [
          "cached-a"
          "fresh-b"
        ];
      };
      # evalWarm under the COLD decision == eval. The cold case is the same code path with the
      # decision saying nothing is clean, not a second one.
      test-evalWarm-cold-decision-equals-eval = {
        expr =
          let
            r = mkRoots {
              n = {
                v = 7;
              };
            };
          in
          (genScope.evalWarm { } {
            scope = r;
            attributes = poison;
            prior = null;
            decision = genScope.coldDecision;
          }).get
            "n"
            "val";
        expected =
          (genScope.eval { } poison (mkRoots {
            n = {
              v = 7;
            };
          })).get
            "n"
            "val";
      };

      test-materialization-walk-selected-root-chain-and-diamond-order =
        let
          ag = genScope.graph;
          diamondEv =
            genScope.eval { parseParent = _: null; }
              {
                children =
                  self: id:
                  if id == "a0" then
                    {
                      b0 = self.node "b0";
                      c0 = self.node "c0";
                    }
                  else if id == "b0" || id == "c0" then
                    { a1 = self.node "a1"; }
                  else
                    { };
                imports = _: _: [ ];
              }
              (
                genScope.mkRoots {
                  parentGraph = ag.overlays (
                    map ag.node [
                      "a0"
                      "b0"
                      "c0"
                      "a1"
                    ]
                  );
                  importGraph = ag.empty;
                  decls = {
                    a0 = { };
                    b0 = { };
                    c0 = { };
                    a1 = { };
                  };
                  kindById = { };
                }
              );
        in
        {
          expr = {
            ids = diamondEv.allNodeIds;
            nodes = builtins.attrNames diamondEv.allNodes;
            sub = builtins.attrNames (diamondEv.subtreeOf "a0");
            whereA = builtins.attrNames (diamondEv.allNodesWhere (node: builtins.substring 0 1 node.id == "a"));
          };
          expected = {
            ids = [
              "a0"
              "b0"
              "a1"
              "c0"
            ];
            nodes = [
              "a0"
              "a1"
              "b0"
              "c0"
            ];
            sub = [
              "a0"
              "a1"
              "b0"
              "c0"
            ];
            whereA = [
              "a0"
              "a1"
            ];
          };
        };

      test-materialization-walk-preserves-first-occurrence-string-context =
        let
          ag = genScope.graph;
          ctxName = builtins.baseNameOf (builtins.toFile "materialization-ctx" "x");
          plain = builtins.unsafeDiscardStringContext ctxName;
          ev =
            genScope.eval { }
              {
                children = self: id: if id == "a" then { ${plain} = self.node plain; } else { };
              }
              (
                genScope.mkRoots {
                  parentGraph = ag.overlays [
                    (ag.node ctxName)
                    (ag.node "a")
                  ];
                  decls = {
                    a = { };
                    ${plain} = { };
                  };
                  kindById = { };
                }
              );
        in
        {
          expr = {
            order = map builtins.unsafeDiscardStringContext ev.allNodeIds;
            firstHasContext = builtins.hasContext (builtins.elemAt ev.allNodeIds 0);
          };
          expected = {
            order = [
              plain
              "a"
            ];
            firstHasContext = true;
          };
        };

      test-materialization-walk-preserves-interleaved-tree-chunks-and-spawn-to-root =
        let
          ag = genScope.graph;
          ev =
            genScope.eval { }
              {
                children =
                  self: id:
                  if id == "h1" then
                    { r2 = self.node "r2"; }
                  else if id == "s1" then
                    { r3 = self.node "r3"; }
                  else
                    { };
              }
              (
                genScope.mkRoots {
                  kinds = genScope.mkKinds [
                    (genScope.mkKind { } "leaf")
                    (genScope.mkKind {
                      below = [ "leaf" ];
                      spawns.leaf.produced = "leaf";
                      spawns.leaf.builder =
                        _: id:
                        if id == "h1" then
                          [
                            {
                              name = "s0";
                              value = { };
                            }
                            {
                              name = "s1";
                              value = { };
                            }
                            {
                              name = "s2";
                              value = { };
                            }
                            {
                              name = "s3";
                              value = { };
                            }
                          ]
                        else
                          [ ];
                    } "host")
                  ];
                  parentGraph = ag.overlays [
                    (ag.node "r0")
                    (ag.node "h1")
                    (ag.node "r2")
                    (ag.node "r3")
                  ];
                  decls = {
                    r0 = { };
                    h1 = { };
                    r2 = { };
                    r3 = { };
                  };
                  kindById.h1 = "host";
                }
              );
        in
        {
          expr = ev.allNodeIds;
          expected = [
            "r0"
            "h1"
            "r2"
            "s0"
            "s1"
            "r3"
            "s2"
            "s3"
          ];
        };

      test-materialization-walk-refuses-two-hosts-spawning-same-id-in-mixed-tail =
        let
          ag = genScope.graph;
          mkSpawnScope =
            {
              extraChildren ? (_: _: { }),
              parseParent ? null,
              hosts ? [
                "h1"
                "h2"
              ],
            }:
            genScope.eval (if parseParent == null then { } else { inherit parseParent; })
              {
                children = extraChildren;
              }
              (
                genScope.mkRoots {
                  kinds = genScope.mkKinds [
                    (genScope.mkKind { } "leaf")
                    (genScope.mkKind {
                      below = [ "leaf" ];
                      spawns.leaf.produced = "leaf";
                      spawns.leaf.builder = _: id: if builtins.elem id hosts then { x = { }; } else { };
                    } "host")
                  ];
                  parentGraph = ag.overlays (
                    map ag.node (
                      [
                        "r0"
                        "r1"
                      ]
                      ++ hosts
                    )
                  );
                  decls = builtins.listToAttrs (
                    map
                      (id: {
                        name = id;
                        value = { };
                      })
                      (
                        [
                          "r0"
                          "r1"
                        ]
                        ++ hosts
                      )
                  );
                  kindById = builtins.listToAttrs (
                    map (id: {
                      name = id;
                      value = "host";
                    }) hosts
                  );
                }
              );
          mixedClash = mkSpawnScope {
            extraChildren = self: id: if id == "r0" then { r1 = self.node "r1"; } else { };
          };
          parsedClash = mkSpawnScope {
            extraChildren = self: id: if id == "r0" then { r1 = self.node "r1"; } else { };
            parseParent = id: if id == "x" then "h1" else null;
          };
          diamondSingleHost = mkSpawnScope {
            hosts = [ "h1" ];
            extraChildren =
              self: id:
              if id == "r0" then
                {
                  r1 = self.node "r1";
                  h1 = self.node "h1";
                }
              else if id == "r1" then
                { h1 = self.node "h1"; }
              else
                { };
          };
        in
        {
          expr = {
            mixedRefused = !(builtins.tryEval (builtins.deepSeq mixedClash.allNodeIds true)).success;
            parsedRefused = !(builtins.tryEval (builtins.deepSeq parsedClash.allNodeIds true)).success;
            singleHostDiamond = diamondSingleHost.allNodeIds;
          };
          expected = {
            mixedRefused = true;
            parsedRefused = true;
            singleHostDiamond = [
              "r0"
              "h1"
              "x"
              "r1"
            ];
          };
        };

      test-materialization-walk-refuses-nonexistent-child-root =
        let
          ag = genScope.graph;
          ev =
            genScope.eval { }
              {
                children = self: id: if id == "r0" then { ghost = self.node "ghost"; } else { };
              }
              (
                genScope.mkRoots {
                  parentGraph = ag.node "r0";
                  decls.r0 = { };
                  kindById = { };
                }
              );
        in
        {
          expr = (builtins.tryEval (builtins.deepSeq ev.allNodeIds true)).success;
          expected = false;
        };

      test-materialization-walk-refuses-duplicate-key-in-children-list =
        let
          ag = genScope.graph;
          ev =
            genScope.eval { }
              {
                children =
                  self: id:
                  if id == "r0" then
                    [
                      {
                        name = "r1";
                        value = self.node "r1";
                      }
                      {
                        name = "r1";
                        value = self.node "r1";
                      }
                    ]
                  else
                    [ ];
              }
              (
                genScope.mkRoots {
                  parentGraph = ag.overlays [
                    (ag.node "r0")
                    (ag.node "r1")
                  ];
                  decls = {
                    r0 = { };
                    r1 = { };
                  };
                  kindById = { };
                }
              );
        in
        {
          expr = (builtins.tryEval (builtins.deepSeq ev.allNodeIds true)).success;
          expected = false;
        };

      test-materialization-walk-leaves-unread-throwing-attributes-unforced =
        let
          ag = genScope.graph;
          ev =
            genScope.eval { }
              {
                children = self: id: if id == "r0" then { r1 = self.node "r1"; } else { };
                boom = _: _: throw "must not force unread attribute";
                v = _: id: if id == "r0" then 42 else throw "must not force unread sibling";
              }
              (
                genScope.mkRoots {
                  parentGraph = ag.overlays [
                    (ag.node "r0")
                    (ag.node "r1")
                  ];
                  decls = {
                    r0 = { };
                    r1 = { };
                  };
                  kindById = { };
                }
              );
        in
        {
          expr = {
            ids = ev.allNodeIds;
            read = ev.get "r0" "v";
          };
          expected = {
            ids = [
              "r0"
              "r1"
            ];
            read = 42;
          };
        };

      test-materialization-walk-terminates-children-and-spawn-cycles-while-parent-cycle-still-refuses =
        let
          ag = genScope.graph;
          childrenCycleEv =
            genScope.eval { }
              {
                children =
                  self: id:
                  if id == "a" then
                    { b = self.node "b"; }
                  else if id == "b" then
                    { a = self.node "a"; }
                  else
                    { };
                imports = _: _: [ ];
              }
              (
                genScope.mkRoots {
                  parentGraph = ag.overlays [
                    (ag.node "a")
                    (ag.node "b")
                  ];
                  importGraph = ag.empty;
                  decls = {
                    a = { };
                    b = { };
                  };
                  kindById = { };
                }
              );
          spawnCycleEv =
            genScope.eval { }
              {
                children = self: id: if id == "s1" then { h1 = self.node "h1"; } else { };
              }
              (
                genScope.mkRoots {
                  kinds = genScope.mkKinds [
                    (genScope.mkKind { } "leaf")
                    (genScope.mkKind {
                      below = [ "leaf" ];
                      spawns.leaf.produced = "leaf";
                      spawns.leaf.builder = _: id: if id == "h1" then { s1 = { }; } else { };
                    } "host")
                  ];
                  parentGraph = ag.node "h1";
                  decls.h1 = { };
                  kindById.h1 = "host";
                }
              );
          parentCycleEv =
            genScope.eval { }
              {
                children = _: _: { };
                imports = _: _: [ ];
              }
              (
                genScope.mkRoots {
                  parentGraph = ag.overlays [
                    (ag.edge {
                      from = "a";
                      to = "b";
                    })
                    (ag.edge {
                      from = "b";
                      to = "a";
                    })
                  ];
                  importGraph = ag.empty;
                  decls = {
                    a = { };
                    b = { };
                  };
                  kindById = { };
                }
              );
        in
        {
          expr = {
            childrenCycleIds = childrenCycleEv.allNodeIds;
            childrenCycleDescendants = genScope.descendants childrenCycleEv "a";
            spawnCycleIds = spawnCycleEv.allNodeIds;
            parentCycleResolveRefused =
              !(builtins.tryEval (
                builtins.deepSeq (genScope.resolve parentCycleEv "a" (genScope.wfl.star (
                  genScope.wfl.letter "parent"
                )) (_: true)) true
              )).success;
          };
          expected = {
            childrenCycleIds = [
              "a"
              "b"
            ];
            childrenCycleDescendants = [ "b" ];
            spawnCycleIds = [
              "h1"
              "s1"
            ];
            parentCycleResolveRefused = true;
          };
        };

      test-spawned-comb-and-chain-deep-root-edge =
        let
          ag = genScope.graph;
          mkComb =
            d: w: edge:
            let
              sid = i: if i == 0 then "h" else "s${toString i}";
              kinds = genScope.mkKinds (
                [ (genScope.mkKind { } "leaf") ]
                ++ map (
                  i:
                  if i == d then
                    genScope.mkKind { } "k${toString i}"
                  else
                    genScope.mkKind {
                      below = (if w > 0 then [ "leaf" ] else [ ]) ++ [ "k${toString (i + 1)}" ];
                      spawns =
                        (
                          if w > 0 then
                            {
                              a = {
                                produced = "leaf";
                                builder =
                                  _: _:
                                  builtins.genList (j: {
                                    name = "l${toString i}_${toString j}";
                                    value = { };
                                  }) w;
                              };
                            }
                          else
                            { }
                        )
                        // {
                          x = {
                            produced = "k${toString (i + 1)}";
                            builder = _: _: [
                              {
                                name = sid (i + 1);
                                value = { };
                              }
                            ];
                          };
                        };
                    } "k${toString i}"
                ) (builtins.genList (i: d - i) (d + 1))
              );
              parseParent =
                id:
                if id == "h" || id == "r" then
                  null
                else if builtins.substring 0 1 id == "l" then
                  sid (builtins.fromJSON (builtins.head (builtins.match "l([0-9]+)_.*" id)))
                else
                  sid (builtins.fromJSON (builtins.substring 1 9 id) - 1);
            in
            genScope.eval { inherit parseParent; }
              {
                children = self: id: if edge && id == sid d then { r = self.node "r"; } else { };
                imports = _: _: [ ];
              }
              (
                genScope.mkRoots {
                  inherit kinds;
                  parentGraph = ag.overlays [
                    (ag.node "h")
                    (ag.node "r")
                  ];
                  importGraph = ag.empty;
                  decls = {
                    h = { };
                    r = { };
                  };
                  kindById = {
                    h = "k0";
                    r = "leaf";
                  };
                }
              );
          twoFaultsEv =
            genScope.eval { parseParent = id: if id == "x" then "A" else null; }
              {
                children =
                  self: id:
                  if id == "A" then
                    { Z = self.node "Z"; }
                  else if id == "Z" then
                    throw "boom-Z"
                  else if id == "x" then
                    throw "boom-x"
                  else
                    { };
                imports = _: _: [ ];
              }
              (
                genScope.mkRoots {
                  kinds = genScope.mkKinds [
                    (genScope.mkKind { } "leaf")
                    (genScope.mkKind {
                      below = [ "leaf" ];
                      spawns.leaf = {
                        produced = "leaf";
                        builder =
                          _: id:
                          if id == "A" then
                            [
                              {
                                name = "x";
                                value = { };
                              }
                            ]
                          else
                            [ ];
                      };
                    } "host")
                  ];
                  parentGraph = ag.overlays [
                    (ag.node "A")
                    (ag.node "Z")
                  ];
                  importGraph = ag.empty;
                  decls = {
                    A = { };
                    Z = { };
                  };
                  kindById = {
                    A = "host";
                    Z = "host";
                  };
                }
              );
        in
        {
          expr = {
            combEdge = (mkComb 2 2 true).allNodeIds;
            combNoEdge = (mkComb 2 2 false).allNodeIds;
            chainEdge = (mkComb 3 0 true).allNodeIds;
            twoFaultsRefused = !(builtins.tryEval (builtins.deepSeq twoFaultsEv.allNodeIds true)).success;
          };
          expected = {
            combEdge = [
              "h"
              "l0_0"
              "l0_1"
              "s1"
              "l1_0"
              "l1_1"
              "s2"
              "r"
            ];
            combNoEdge = [
              "h"
              "l0_0"
              "l0_1"
              "s1"
              "l1_0"
              "l1_1"
              "s2"
              "r"
            ];
            chainEdge = [
              "h"
              "s1"
              "s2"
              "s3"
              "r"
            ];
            twoFaultsRefused = true;
          };
        };
    };
}
