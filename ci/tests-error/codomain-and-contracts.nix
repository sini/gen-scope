{
  genScope,
  genPreludeLib,
  genGraph,
  ...
}:
let
  H = import ./_helpers.nix { inherit genScope genPreludeLib; };
  inherit (H)
    exactly
    ;
in
{
  # ── THE DECLARED RELATION'S INPUT TYPE, AND THE THREE ENTRIES THAT STATE IT ──
  # `gen-graph` ships the CONSTRUCTOR, the shared TYPE and the discriminator, and deliberately no
  # refusal helper: a refusal minted there would name `gen-graph` for a defect at this library's
  # door. So each entry states its OWN, naming itself — and a discriminator no consumer calls is a
  # guard nobody calls, which is what these cells hold.
  #
  # BOTH DETAIL ARMS ARE EXERCISED, one per entry, `evalWarm` repeating the lambda arm under its own
  # name, because they are not interchangeable. A bare
  # relation is a `lambda` and the type names it usefully; a hand-assembled attrset carrying an
  # `index` and a `dependencies` has the right SHAPE — `builtins.typeOf` says `set` and tells the
  # reader nothing — so that arm names the CONSTRUCTOR that was missed instead. The second arm is
  # the one that matters: the predicate is NOMINAL on purpose, and this value is precisely the
  # bypass a structural predicate would admit.
  #
  # THE SUBJECT HERE IS THE MESSAGE. That the refusals FIRE, that the third state survives them, and
  # that a contracted relation is served are in `tests/declared-relation-contract.nix`, whose
  # controls are what separate "this entry refused" from "this entry refuses everything".
  config.flake.testsError.declared-relation-contract-refusals =
    let
      contractScope = genScope.mkRoots {
        parentGraph = genScope.graph.node "solo";
        decls.solo.v = 1;
        kindById = { };
      };
      attributes = {
        children = _self: _id: { };
        self-v = self: id: (self.node id).decls.v;
      };
      # A hand-assembled value with the constructor's own field names and no tag: the bypass the
      # nominal predicate exists to refuse.
      forged = {
        index = { };
        dependencies = _: [ ];
      };
    in
    {
      # `foldEquations`, on a BARE relation — the shape every caller wrote before the contract
      # existed, and the one a consumer reaches for by habit.
      test-foldEquations-refuses-an-uncontracted-relation-by-name = {
        expr = genScope.foldEquations { } {
          scope = contractScope;
          parseParent = _: null;
          schedule.equations = {
            children = {
              name = "children";
              kind = "nta";
              readsAttrs = [ ];
              stratum = "structural";
              compute = _self: _id: { };
            };
          };
          declaredDependencies = _: [ ];
        };
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.foldEquations: `declaredDependencies` must be the relation `gen-graph.mkDeclaredEdges` returns; received a lambda. Build it with `gen-graph.mkDeclaredEdges` and pass the result: the relation is contracted where it is constructed, so a value this entry cannot tell apart from a contracted one is one it must refuse.";
        };
      };

      # A reusing fold is handed its prior and its decision as a pair. One without the other is
      # refused at the entry by name, never read as a cold fold that silently dropped the prior.
      test-foldEquations-prior-without-decision-is-refused-by-name = {
        expr =
          (genScope.foldEquations { prior = genScope.eval { } attributes contractScope; } {
            scope = contractScope;
            parseParent = _: null;
            schedule.equations = builtins.mapAttrs (name: compute: {
              inherit name compute;
              kind = if name == "children" then "nta" else "synthesized";
              readsAttrs = [ ];
              stratum = if name == "children" then "structural" else "resolution";
            }) attributes;
            declaredDependencies = import ../tests/_fixtures/declared.nix {
              inherit genGraph;
              scope = contractScope;
            } { };
          }).eval.get
            "solo"
            "self-v";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.foldEquations: `prior` and `decision` are given together or not at all; received only `prior`";
        };
      };

      # `eval`, on the FORGED attrset. The delegate names ITSELF rather than borrowing the fold's
      # name: an evaluator reached directly is a different door, and a message naming the wrong one
      # sends a reader to a call site they did not make.
      test-eval-refuses-a-forged-relation-by-name = {
        expr =
          (genScope.eval {
            declaredDependencies = forged;
          } attributes contractScope).get
            "solo"
            "self-v";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.eval: `declaredDependencies` must be the relation `gen-graph.mkDeclaredEdges` returns; received an attrset that `mkDeclaredEdges` did not build. Build it with `gen-graph.mkDeclaredEdges` and pass the result: the relation is contracted where it is constructed, so a value this entry cannot tell apart from a contracted one is one it must refuse.";
        };
      };

      # `evalWarm`, on a BARE relation. It checks under its own name, as `foldEquations` does; were
      # the check left to the `eval` it delegates to, the refusal would name `gen-scope.eval`, a
      # call the caller never made.
      test-evalWarm-refuses-an-uncontracted-relation-by-name = {
        expr =
          (genScope.evalWarm { declaredDependencies = _: [ ]; } {
            scope = contractScope;
            inherit attributes;
            prior = genScope.eval { } attributes contractScope;
            decision = genScope.mkDecision {
              isClean = _: false;
              reusable = _: [ ];
            };
          }).get
            "solo"
            "self-v";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.evalWarm: `declaredDependencies` must be the relation `gen-graph.mkDeclaredEdges` returns; received a lambda. Build it with `gen-graph.mkDeclaredEdges` and pass the result: the relation is contracted where it is constructed, so a value this entry cannot tell apart from a contracted one is one it must refuse.";
        };
      };
    };

  # ── THE READ SEAM'S REFUSAL, BY MESSAGE ──
  # `codomain-read-guard` asserts that `self.get` and `self.getRepresentative` refuse across an
  # undeclared edge, and that the validator's text is what it should be. Neither reaches the text a
  # seam actually RAISES: a guard throwing the record seam's text, or another demand form's, passes
  # every `tryEval` cell there. These pin the raised text, one cell per demand form.
  config.flake.testsError.codomain-read-guard-refusals =
    let
      readScope = genScope.mkRoots {
        parentGraph = genScope.graph.overlays [
          (genScope.graph.edge {
            from = "a";
            to = "root";
          })
          (genScope.graph.edge {
            from = "b";
            to = "root";
          })
        ];
        decls = {
          root.v = 0;
          a.v = 1;
          b.v = 2;
        };
        kindById = { };
      };
      peerOf = id: if id == "a" then "b" else "a";
      attributes = {
        children = _self: _id: { };
        own-v = self: id: (self.node id).decls.v;
        own-rep =
          genScope.circular
            {
              carrier = {
                bottom = 0;
                leq = x: y: x <= y;
                height = 2;
                quotient = true;
              };
            }
            (
              self: id: _prev:
              (self.node id).decls.v
            );
        peer-get = self: id: self.get (peerOf id) "own-v";
        peer-rep = self: id: (self.getRepresentative (peerOf id) "own-rep").representative;
      };
      emptyCtx = genScope.foldEquations { } {
        scope = readScope;
        declaredDependencies = import ../tests/_fixtures/declared.nix {
          inherit genGraph;
          scope = readScope;
        } { };
        schedule.equations = builtins.mapAttrs (name: compute: {
          inherit name compute;
          kind =
            if name == "children" then
              "nta"
            else if name == "own-rep" then
              "circular"
            else
              "synthesized";
          readsAttrs = [ ];
          stratum = if name == "children" then "structural" else "resolution";
        }) attributes;
        parseParent = id: readScope.nodes.${id}.parent or null;
      };
    in
    {
      test-get-raises-the-read-seams-text = {
        expr = emptyCtx.eval.get "a" "peer-get";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: node 'a' read attribute 'own-v' of node 'b' through `self.get`, and 'b' is not in the dependency relation 'a' declared: []. A body may not read across an edge its node did not declare — the relation a grammar gate runs over is contracted at every firing, so an undeclared read would make the declaration false while the evaluation still answered. Declare 'b' among 'a's dependencies; a traversal that ranges over the graph declares the range it ranges over.";
        };
      };
      test-getRepresentative-raises-the-read-seams-text = {
        expr = emptyCtx.eval.get "a" "peer-rep";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: node 'a' read attribute 'own-rep' of node 'b' through `self.getRepresentative`, and 'b' is not in the dependency relation 'a' declared: []. A body may not read across an edge its node did not declare — the relation a grammar gate runs over is contracted at every firing, so an undeclared read would make the declaration false while the evaluation still answered. Declare 'b' among 'a's dependencies; a traversal that ranges over the graph declares the range it ranges over.";
        };
      };
    };

  # ── THE CLOSED BODY READER'S REFUSALS, BY MESSAGE ──
  # `codomain-closed-reader` asserts THAT each tombstone and each newly guarded name refuses, and
  # that the validator names each capability; these pin the text the reader RAISES. Each tombstone
  # raises its validator's capability text (one cell per name, so a tombstone raising another's text
  # reds), the facade's text is pinned literally, and the three names guarded at this seam raise the
  # edge text naming their entry. The last cell is the evaluator's, not this library's: a name the
  # reader never carried aborts as a missing attribute, which `tryEval` does not catch, so it is
  # matched on the evaluator's own sentence and not anchored.
  config.flake.testsError.codomain-closed-reader-refusals =
    let
      cr = import ../tests/_fixtures/closed-reader.nix { inherit genScope genGraph; };
      capability =
        through:
        genScope.seamAcquisitionDefect {
          reader = null;
          target = null;
          declared = [ ];
          inherit through;
        };
    in
    builtins.listToAttrs (
      map (n: {
        name = "test-tombstone-${n}-raises-its-capability-text";
        value = {
          expr = cr.nakedOf (self: self.${n});
          expectedError = {
            type = "ThrownError";
            msg = exactly (capability n);
          };
        };
      }) cr.tombs
    )
    // {
      test-the-facade-tombstone-names-the-capability-and-its-repair = {
        expr = cr.nakedOf (self: self.facade.get "producer" "val");
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: an armed body's reader does not carry `self.facade`. The reader a body is handed is closed to its guarded demand forms (`node`, `get`, `getRepresentative`, `getNta`, `getHostAt`, `_childOrder`), the enumeration `allNodeIds` and the armed-reader marker `reader`, so that a body cannot read across an edge its node did not declare. The facade is the evaluation record's published surface for a caller of the evaluation; a body reads through `self.get <id> <attr>`, with <id> declared.";
        };
      };
      test-getNta-raises-the-edge-text = {
        expr = cr.ntaUndeclared.get "r" "readA";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: node 'r' read attribute 'v' of node '${cr.childA}' through `self.getNta`, and '${cr.childA}' is not in the dependency relation 'r' declared: []. A body may not read across an edge its node did not declare — the relation a grammar gate runs over is contracted at every firing, so an undeclared read would make the declaration false while the evaluation still answered. Declare '${cr.childA}' among 'r's dependencies; a traversal that ranges over the graph declares the range it ranges over.";
        };
      };
      test-getHostAt-raises-the-edge-text = {
        expr = cr.ntaUndeclared.get cr.childA "hp";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: node '${cr.childA}' read attribute 'pos' of node 'r' through `self.getHostAt`, and 'r' is not in the dependency relation '${cr.childA}' declared: []. A body may not read across an edge its node did not declare — the relation a grammar gate runs over is contracted at every firing, so an undeclared read would make the declaration false while the evaluation still answered. Declare 'r' among '${cr.childA}'s dependencies; a traversal that ranges over the graph declares the range it ranges over.";
        };
      };
      test-childOrder-raises-the-edge-text = {
        expr = cr.rawCold "childOrder";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: node 'consumer' read attribute 'children' of node 'parent' through `self._childOrder`, and 'parent' is not in the dependency relation 'consumer' declared: []. A body may not read across an edge its node did not declare — the relation a grammar gate runs over is contracted at every firing, so an undeclared read would make the declaration false while the evaluation still answered. Declare 'parent' among 'consumer's dependencies; a traversal that ranges over the graph declares the range it ranges over.";
        };
      };
      test-a-future-name-aborts-as-a-missing-attribute = {
        expr = cr.nakedOf (self: (builtins.tryEval self.zzFuture).success);
        expectedError = {
          type = "EvalError";
          msg = "attribute 'zzFuture' missing";
        };
      };
    };

  # ── PRODUCER-BOUNDED DELEGATION'S REFUSALS, BY MESSAGE ──
  # `reader-delegation` asserts THAT a handed reader's undeclared target and the consumer's own
  # undeclared read refuse; these pin WHOSE relation each refusal consulted. A reader handed out as a
  # value names its producer and the producer's declaration, never the node whose body holds it.
  config.flake.testsError.reader-delegation-refusals =
    let
      d = import ../tests/_fixtures/reader-delegation.nix { inherit genScope genGraph; };
    in
    {
      test-a-handed-readers-refusal-names-its-producers-relation = {
        expr = d.beyondGet;
        expectedError = {
          type = "ThrownError";
          msg = exactly (
            genScope.seamAcquisitionDefect {
              reader = "producer";
              target = "gk";
              attrName = "val";
              through = "self.get";
              declared = [ "kid" ];
            }
          );
        };
      };
      test-the-consumers-own-refusal-names-its-own-relation = {
        expr = d.ownGet;
        expectedError = {
          type = "ThrownError";
          msg = exactly (
            genScope.seamAcquisitionDefect {
              reader = "cOwn";
              target = "kid";
              attrName = "val";
              through = "self.get";
              declared = [ "producer" ];
            }
          );
        };
      };
    };
}
