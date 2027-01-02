{
  lib,
  genScope,
  genPreludeLib,
  genGraph,
  ...
}:
let
  H = import ./_helpers.nix { inherit genScope genPreludeLib; };
  inherit (H)
    exactly
    refusals
    ;

  # The assembly's own fold, over module sets the cell builds: the real module set has no duplicate
  # to refuse, so what the library's evaluation shows is that the merge MERGES, and a synthetic set
  # is what shows it refuses — and names both contributors while doing it.
  mergeSurface = import ../../lib/merge-surface.nix { prelude = genPreludeLib; };
in
{
  # Every door's refusals, each message pinned to the byte on the real path, over
  # the door table (`ci/doors.nix`). Per OPTIONS step: an unknown option and a non-set argument
  # refused naming the door. Per RECORD step: a missing field and a non-set argument refused naming
  # the door, and — behind an options step — each of that step's names given on the record refused
  # by name (`optionsStep`, G10). Catchability and the admitting halves are `tests/door-checks.nix`.
  config.flake.testsError.door-checks =
    let
      F = import ../doors.nix { inherit genScope genGraph; };
      thrown = expr: msg: {
        inherit expr;
        expectedError = {
          type = "ThrownError";
          msg = exactly msg;
        };
      };
      optionCells =
        name: d:
        let
          door = "gen-scope.${name}";
        in
        {
          "test-${name}-options-unknown-refused" = thrown (genScope.${name} { unknownField = 1; }) (
            refusals.unknownOption door d.optional "unknownField"
          );
          "test-${name}-options-non-set-refused" = thrown (genScope.${name} 1) (
            refusals.optionsNotASet door d.optional 1
          );
        };
      recordCells =
        name: d:
        let
          door = "gen-scope.${name}";
        in
        {
          "test-${name}-record-missing-field-refused" = thrown (d.step (
            builtins.removeAttrs d.good [ d.drop ]
          )) (refusals.missingField door d.required d.drop);
          "test-${name}-record-non-set-refused" = thrown (d.step 1) (
            refusals.recordNotASet door d.required 1
          );
        }
        // (
          if d ? guardedBy then
            builtins.listToAttrs (
              map (o: {
                name = "test-${name}-record-misplaced-option-${o}-refused";
                value = thrown (d.step (d.good // { ${o} = null; })) (
                  refusals.guardedField door "gen-scope.${d.guardedBy}" o
                );
              }) F.options.${d.guardedBy}.optional
            )
          else
            { }
        );
    in
    builtins.foldl' (acc: name: acc // optionCells name F.options.${name}) { } (
      builtins.attrNames F.options
    )
    // builtins.foldl' (acc: name: acc // recordCells name F.records.${name}) { } (
      builtins.attrNames F.records
    )
    // {
      # Omitted `eq` is distinct from explicitly passed `eq = null`: `eq = null` is not accepted.
      test-inheritSet-explicit-null-eq-is-not-accepted = {
        expr =
          let
            roots = genScope.mkRoots {
              parentGraph = genScope.graph.node "a";
              decls.a.supp = [
                "x"
                "y"
              ];
            };
            ev = genScope.eval { } {
              children = _: _: { };
              imports = _: _: [ ];
              marks = _: _: [ ];
              supp = genScope.inheritSet { eq = null; } (node: node.decls.supp or null);
            } roots;
          in
          builtins.length (ev.get "a" "supp");
        expectedError = {
          type = "TypeError";
          msg = "attempt to call something which is not a function";
        };
      };
    };

  # ── THE IDENTIFIER DOORS ──
  # A record handed where a node identifier goes — the node VALUE, typically — used to abort past
  # `tryEval` on an attribute lookup, or answer `false`/`[ ]` about a name no node carries. Each cell
  # names the door that refuses: the evaluators' `self.node`/`self.get`, which every structural query
  # reaches by composition; the three queries that hold a name they only compare; and the minting
  # entry. `evalDebug` builds its own accessor and `evalWarm` reaches `eval`'s, so each is driven here
  # rather than assumed from the production evaluator's cells.
  config.flake.testsError.identifier-door-refusals =
    let
      S = genScope;
      roots = S.mkRoots {
        parentGraph = S.graph.edge {
          from = "b";
          to = "a";
        };
      };
      attributes = {
        x = self: id: 1;
        children =
          self: id:
          builtins.removeAttrs (builtins.intersectAttrs { b = 0; } roots.nodes) (
            if id == "a" then [ ] else [ "b" ]
          );
        imports = self: id: [ ];
        "edges-I" = self: id: [ ];
      };
      self = S.eval { } attributes roots;
      debug = S.evalDebug {
        parseParent = id: if id == "b" then "a" else null;
      } attributes roots;
      warm = S.evalWarm { } {
        scope = roots;
        inherit attributes;
        prior = self;
        decision = S.mkDecision {
          isClean = _: false;
          reusable = _: [ ];
        };
      };
      X = {
        name = "a";
      };
      mint =
        ident: relatum:
        S.mintStrata { } [
          {
            pass = 0;
            identifier = "pewter";
            kind = "thimble";
            relata = { };
            content = { };
            site = "p0";
          }
          {
            pass = 1;
            identifier = ident;
            kind = "basting";
            relata.warp = relatum;
            content = { };
            site = "p1";
          }
        ];
      refused = who: noun: {
        type = "ThrownError";
        msg = exactly "gen-scope.${who}: got set, expected ${noun} (a string)";
      };
      # gen-graph's identifier refusal, composed with this library's own literal door and value:
      # the text is gen-graph's `notAnIdentifier`, the door is gen-scope's.
      refusedId = who: {
        type = "ThrownError";
        msg = exactly ((genGraph.key "gen-scope").notAnIdentifier who { });
      };
      node = refusedId "self.node";
      get = refusedId "self.get";
    in
    {
      test-self-node-refuses-a-record = {
        expr = self.node X;
        expectedError = node;
      };
      test-self-get-refuses-a-record = {
        expr = self.get X "x";
        expectedError = get;
      };
      test-evalDebug-node-refuses-a-record = {
        expr = debug.node X;
        expectedError = node;
      };
      test-evalDebug-get-refuses-a-record = {
        expr = debug.get X "x";
        expectedError = get;
      };
      test-evalDebug-getTraced-refuses-a-record = {
        expr = (debug.getTraced X "x").trace;
        expectedError = refusedId "self.getTraced";
      };
      # The child-channel record's reader, which the structural queries reach on `evalDebug`.
      test-evalDebug-childrenIds-refuses-a-record-at-self-get = {
        expr = S.childrenIds debug X;
        expectedError = get;
      };
      test-evalWarm-node-refuses-a-record = {
        expr = warm.node X;
        expectedError = node;
      };
      test-evalWarm-get-refuses-a-record = {
        expr = warm.get X "x";
        expectedError = get;
      };
      test-parent-refuses-a-record-at-self-node = {
        expr = S.parent self X;
        expectedError = node;
      };
      test-ancestors-refuses-a-record-at-self-node = {
        expr = S.ancestors self X;
        expectedError = node;
      };
      test-children-refuses-a-record-at-self-get = {
        expr = S.children self X;
        expectedError = get;
      };
      test-childrenIds-refuses-a-record-at-self-get = {
        expr = S.childrenIds self X;
        expectedError = get;
      };
      test-descendants-refuses-a-record-at-self-get = {
        expr = S.descendants self X;
        expectedError = get;
      };
      test-followEdge-refuses-a-record-at-self-get = {
        expr = S.followEdge "I" self X;
        expectedError = refusedId "resolve";
      };
      test-collectImports-refuses-a-record-at-self-get = {
        expr = S.collectImports (_: _: [ ]) self X;
        expectedError = refusedId "resolve";
      };
      test-isAncestor-refuses-a-record-it-would-only-compare = {
        expr = S.isAncestor self X "b";
        expectedError = refused "isAncestor" "a node identifier";
      };
      test-isDescendant-refuses-a-record-it-would-only-compare = {
        expr = S.isDescendant self X "a";
        expectedError = refused "isDescendant" "a node identifier";
      };
      test-nodesByKind-refuses-a-record-kind = {
        expr = S.nodesByKind self X;
        expectedError = refused "nodesByKind" "a kind name";
      };
      test-mintStrata-refuses-a-record-identifier = {
        expr = builtins.attrNames (mint X "pewter").nodes;
        expectedError = refusedId "mintStrata: an emitter's identifier";
      };
      test-mintStrata-refuses-a-record-relatum = {
        expr = builtins.attrNames (mint "b1" { name = "pewter"; }).nodes;
        expectedError = refusedId "mintStrata: relatum 'warp' of 'b1'";
      };
    };

  # ── THE RENAMED FIELD AND THE NODE-IDENTIFIER DOORS ──
  # `types` is no option of `mkRoots`: the plain unknown-option text, with no retired arm. A node
  # handed to an algebraic-graph constructor is a string, and anything else is refused by the
  # constructor's own name (OQ13 arm a); the boolean halves are `tests/grammar-renames.nix`.
  config.flake.testsError.grammar-renames-refusals =
    let
      forced = v: builtins.deepSeq v v;
    in
    {
      test-mkRoots-refuses-types-as-an-unknown-option = {
        expr = forced (genScope.mkRoots { types = { }; });
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.mkRoots: 'types' is not an option of this door; the options are closed (accepted: 'containedAs', 'decls', 'edgeGraphs', 'importGraph', 'kindById', 'kinds', 'parentGraph', 'strict') (in prelude.checkOptions)";
        };
      };
      test-node-refuses-a-non-string-node-by-its-own-name = {
        expr = forced (genScope.graph.node 1);
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.graph.node: got int, expected a node identifier (a string)";
        };
      };
      test-nodes-refuses-a-non-string-node-by-its-own-name = {
        expr = forced (genScope.graph.nodes [ null ]);
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.graph.nodes: got null, expected a node identifier (a string)";
        };
      };
      test-edge-refuses-a-non-string-node-by-its-own-name = {
        expr = forced (
          genScope.graph.edge {
            from = "a";
            to = { };
          }
        );
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.graph.edge: got set, expected a node identifier (a string)";
        };
      };
      test-edges-refuses-a-non-string-node-by-its-own-name = {
        expr = forced (
          genScope.graph.edges [
            {
              from = "a";
              to = 2;
            }
          ]
        );
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.graph.edges: got int, expected a node identifier (a string)";
        };
      };
      test-path-refuses-a-non-string-node-by-its-own-name = {
        expr = forced (genScope.graph.path [ { } ]);
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.graph.path: got set, expected a node identifier (a string)";
        };
      };
      test-circuit-refuses-a-non-string-node-by-its-own-name = {
        expr = forced (
          genScope.graph.circuit [
            "a"
            true
          ]
        );
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.graph.circuit: got bool, expected a node identifier (a string)";
        };
      };
      test-star-refuses-a-non-string-node-by-its-own-name = {
        expr = forced (genScope.graph.star (x: x) [ "b" ]);
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.graph.star: got lambda, expected a node identifier (a string)";
        };
      };
      test-clique-refuses-a-non-string-node-by-its-own-name = {
        expr = forced (
          genScope.graph.clique [
            "a"
            [ ]
          ]
        );
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.graph.clique: got list, expected a node identifier (a string)";
        };
      };
      test-tree-refuses-a-non-string-node-by-its-own-name = {
        expr = forced (
          genScope.graph.tree {
            root = 1;
            children = [ ];
          }
        );
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.graph.tree: got int, expected a node identifier (a string)";
        };
      };
      test-forest-refuses-a-non-string-node-by-its-own-name = {
        expr = forced (
          genScope.graph.forest [
            {
              root = "a";
              children = [
                {
                  root = 2.5;
                  children = [ ];
                }
              ];
            }
          ]
        );
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.graph.forest: got float, expected a node identifier (a string)";
        };
      };
    };

  # ── THE ASSEMBLY'S REFUSAL ──
  # A duplicated export is refused by the fold that builds the library's surface. `tryEval` can say
  # THAT it refused, and `ci/tests/merge-surface.nix` does; WHICH name and WHICH two modules is a
  # claim about the text, and a shadowing whose message named only the key would leave a reader
  # hunting sixteen modules for the second contributor.
  config.flake.testsError.assembly-refusal = {
    test-a-duplicated-export-names-the-key-and-both-modules = {
      expr = builtins.attrNames (mergeSurface {
        alpha = {
          one = 1;
        };
        beta = {
          one = 2;
        };
      });
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: 'one' is exported by both 'alpha' and 'beta', and the library refuses a duplicate export rather than resolving it by position";
      };
    };
  };
}
