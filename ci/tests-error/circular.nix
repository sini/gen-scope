{
  genScope,
  genPreludeLib,
  genGraph,
  ...
}:
let
  H = import ./_helpers.nix { inherit genScope genPreludeLib; };
  inherit (H)
    circular
    exactly
    ;
in
{
  # ── THE CIRCULAR CARRIER'S REFUSALS, EACH BY ITS OWN TEXT ──
  # A caller must act differently on each of these and `tryEval` cannot tell them apart: an absent
  # carrier is a declaration missing, a malformed one is a declaration wrong, an antitone step is
  # the STEP disagreeing with the declared order, and an exhausted height is the DECLARATION
  # disagreeing with the step. The last two are the pair the combinator this replaces reported with
  # one message — "did not converge after N iterations" — which named the iteration count for both
  # and the cause for neither. Splitting them is the reason the cells are worth their text.
  #
  # The combinator is applied DIRECTLY rather than through an evaluator: `eval`'s `get` wraps every
  # attribute in `addErrorContext`, and these cells are about what the carrier says, not about
  # where a reader was standing when it said it. `null` is a legitimate `self` here because no arm
  # reached below applies it.
  config.flake.testsError.circular-refusals =
    let
      # The declaration is reached THROUGH THE EVALUATOR: under the kind-tagged declaration shape
      # an applied `circular` is a record, and the carrier refusal fires at the instance's FIRST
      # DEMAND on the demand path — the texts below survive that relocation byte-identically.
      run =
        carrierArg: f:
        (genScope.eval { }
          {
            children = _self: _id: { };
            imports = _self: _id: [ ];
            probe = circular carrierArg f;
          }
          (
            genScope.mkRoots {
              parentGraph = genScope.graph.node "n";
              importGraph = genScope.graph.empty;
              decls.n = { };
              kindById = { };
            }
          )
        ).get
          "n"
          "probe";
      ascending = {
        bottom = 0;
        leq = a: b: a <= b;
        height = 3;
        quotient = false;
      };
    in
    {
      test-an-absent-carrier-names-the-three-terms = {
        expr = run { } (
          _self: _id: prev:
          prev
        );
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: circular attribute on 'n' declares no `carrier` — a circular attribute is well defined only over one, and its three terms are a bottom, an order and a bounded height (Söderberg & Hedin 2013 §4.1)";
        };
      };

      test-a-carrier-that-is-not-a-record-names-what-arrived = {
        expr = run { carrier = 5; } (
          _self: _id: prev:
          prev
        );
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: circular attribute on 'n' declares a `carrier` that is a int rather than a { bottom, leq, height } record";
        };
      };

      # `bottom` is checked for PRESENCE and not against null, because null is a value some lattices
      # really do carry as their least element — the sentinel discipline that lets an absent
      # `carrier` be named cannot be spent twice on the same record.
      test-a-carrier-with-no-bottom-is-refused = {
        expr =
          run
            {
              carrier = {
                leq = a: b: a <= b;
                height = 1;
              };
            }
            (
              _self: _id: prev:
              prev
            );
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: circular attribute on 'n' declares a `carrier` with no `bottom` (the starting point of the fixed-point iteration)";
        };
      };

      test-a-carrier-with-no-leq-is-refused = {
        expr =
          run
            {
              carrier = {
                bottom = 0;
                height = 1;
              };
            }
            (
              _self: _id: prev:
              prev
            );
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: circular attribute on 'n' declares a `carrier` with no `leq` (the order the step is required to ascend)";
        };
      };

      # The arm that keeps an unapplicable order from ending the evaluation in the evaluator's
      # words. Without it `leq prev next` is "attempt to call something which is not a function" —
      # uncatchable, and carrying no name of ours.
      test-a-leq-that-cannot-be-applied-is-refused = {
        expr =
          run
            {
              carrier = {
                bottom = 0;
                leq = "not an order";
                height = 1;
              };
            }
            (
              _self: _id: prev:
              prev
            );
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: circular attribute on 'n' declares a `carrier` whose `leq` cannot be applied (it is a string)";
        };
      };

      test-a-carrier-with-no-height-is-refused = {
        expr =
          run
            {
              carrier = {
                bottom = 0;
                leq = a: b: a <= b;
              };
            }
            (
              _self: _id: prev:
              prev
            );
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: circular attribute on 'n' declares a `carrier` with no `height` (the lattice's bounded height, from which the iteration bound is derived)";
        };
      };

      test-a-height-that-is-not-an-integer-is-refused = {
        expr =
          run
            {
              carrier = {
                bottom = 0;
                leq = a: b: a <= b;
                height = "tall";
              };
            }
            (
              _self: _id: prev:
              prev
            );
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: circular attribute on 'n' declares a `carrier` whose `height` is a string rather than an integer";
        };
      };

      test-a-negative-height-is-refused = {
        expr =
          run
            {
              carrier = {
                bottom = 0;
                leq = a: b: a <= b;
                height = -1;
              };
            }
            (
              _self: _id: prev:
              prev
            );
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: circular attribute on 'n' declares a `carrier` whose `height` is -1, and a lattice has no negative height";
        };
      };

      # ── THE TWO THE OLD MESSAGE CONFLATED ──
      # An ANTITONE step, refused at the first iteration that does not ascend rather than after the
      # cap's worth of recomputations. Under an equality convergence test this failure was invisible
      # by construction: consecutive states of an oscillation are never equal, so the run could only
      # ever end by exhausting its budget.
      test-an-antitone-step-names-monotonicity-and-the-iteration = {
        expr = run { carrier = ascending; } (
          _self: _id: prev:
          if prev == 0 then 1 else 0
        );
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: circular attribute on 'n' took a step its declared order does not ascend, at iteration 1 — the step is not monotone on the declared carrier, so the iteration is not a Kleene ascent and no least fixed point is being computed";
        };
      };

      test-replacing-an-import-after-shadowing-does-not-ascend = {
        expr =
          (import ../tests/_fixtures/circular-imports.nix genScope {
            shadow = true;
            accumulate = false;
          }).imports;
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: circular attribute on 'n' took a step its declared order does not ascend, at iteration 1 — the step is not monotone on the declared carrier, so the iteration is not a Kleene ascent and no least fixed point is being computed";
        };
      };

      # A perfectly MONOTONE step on a carrier whose declared height is too small for it. Same
      # boolean as the cell above, different fact: the step is sound and the declaration is wrong,
      # and the message refutes the declaration by name.
      test-an-exhausted-height-refutes-the-declaration = {
        expr = run { carrier = ascending; } (
          _self: _id: prev:
          prev + 1
        );
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: circular attribute on 'n' is still ascending after 4 steps, so the declared height of 3 is exceeded — the bound is derived from the declaration, and what this refutes is the declaration rather than an iteration budget";
        };
      };
    };

  # ── THE QUOTIENT ACCESSOR OBLIGATION (ADR-0020 never-silence, ADR-0008 §3) ──
  # The two demand forms refuse by name on the declarations the other one serves: `get` on a
  # quotient carrier, `getRepresentative` on anything else. Pinned on every channel that carries
  # them — top level, a step's own accessor, the reuse path, the debug evaluator — because a
  # `tryEval` boolean cannot tell this refusal from any other throw on the same path: the warm
  # fixture's recompute arm throws too, and only the text says which one fired. The answers and the
  # controls are `tests/quotient-accessor.nix`.
  config.flake.testsError.quotient-accessor-refusals =
    let
      inherit (import ../tests/_fixtures/quotient-accessor.nix { inherit genScope; })
        r
        debug
        warm
        warmFacade
        ;
      rawOnQuotient = id: attrName: {
        type = "ThrownError";
        msg = exactly "gen-scope: self.get '${attrName}' on '${id}' demands a raw value of a quotient-converged instance — its carrier declares `quotient = true`, so what converged is a class representative under the declared order and not a fixed point of the step. Read it with `getRepresentative`, which returns it tagged.";
      };
    in
    {
      test-a-raw-get-on-a-quotient-instance-is-refused-by-name = {
        expr = r.get "node" "enriched";
        expectedError = rawOnQuotient "node" "enriched";
      };

      test-getRepresentative-on-a-non-quotient-instance-is-refused-by-name = {
        expr = r.getRepresentative "node" "counter";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: getRepresentative 'counter' on 'node' names an attribute whose declaration is not a quotient carrier — its value is not a class representative. Read it with `get`.";
        };
      };

      test-a-steps-raw-get-on-a-quotient-instance-is-refused-by-name = {
        expr = r.get "node" "reader";
        expectedError = rawOnQuotient "node" "enriched";
      };

      test-the-warm-paths-raw-get-is-refused-by-name-not-recomputed = {
        expr = warm.get "node" "enriched";
        expectedError = rawOnQuotient "node" "enriched";
      };

      # A prior without the representative demand (a plane facade) is refused by name at the serve,
      # not left to abort on a missing attribute.
      test-a-warm-prior-without-getRepresentative-is-refused-by-name = {
        expr = warmFacade.getRepresentative "node" "enriched";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: the decision reuses 'enriched' on 'node', a quotient carrier, but the prior evaluation supplied carries no `getRepresentative` (its names: get, nodeIds, resolutional). A clean quotient attribute is served through `getRepresentative`; hand `evalWarm` the prior evaluation record, not its plane facade.";
        };
      };

      test-evalDebug-raw-get-on-a-quotient-instance-is-refused-by-name = {
        expr = debug.get "node" "enriched";
        expectedError = rawOnQuotient "node" "enriched";
      };

      # The identifier door names the entry the caller used, on both evaluators.
      test-getRepresentative-names-itself-at-the-identifier-door = {
        expr = r.getRepresentative { name = "node"; } "enriched";
        expectedError = {
          type = "ThrownError";
          msg = exactly ((genGraph.key "gen-scope").notAnIdentifier "self.getRepresentative" { });
        };
      };

      test-evalDebug-getRepresentative-names-itself-at-the-identifier-door = {
        expr = debug.getRepresentative { name = "node"; } "enriched";
        expectedError = {
          type = "ThrownError";
          msg = exactly ((genGraph.key "gen-scope").notAnIdentifier "self.getRepresentative" { });
        };
      };
    };

  # ── THE DOMAIN CARRIER'S REFUSALS, EACH BY ITS OWN TEXT ──
  # Four different facts, and a caller acts differently on each: a kind vocabulary that was never
  # registered, a spelling the registry does not carry, an expansion declared outside the registry
  # altogether, and a builder choosing its child's kind while it fires. `tryEval` reports one
  # boolean for all four, and the booleans live beside their controls in `tests/build-nodes.nix`
  # and `tests/hoag.nix`.
  config.flake.testsError.domain-carrier-refusals =
    let
      lowHigh =
        spawn:
        genScope.mkKinds [
          (genScope.mkKind { } "low")
          (genScope.mkKind {
            below = [ "low" ];
            spawns.low.produced = "low";
            spawns.low.builder = spawn;
          } "high")
        ];
      runWith =
        kinds: attributes:
        builtins.deepSeq
          (genScope.eval { }
            (
              {
                children = _self: _id: { };
                imports = _self: _id: [ ];
              }
              // attributes
            )
            (
              genScope.mkRoots {
                inherit kinds;
                parentGraph = genScope.graph.node "h";
                kindById.h = "high";
              }
            )
          ).allNodes
          null;
    in
    {
      test-declaring-types-with-no-registry-names-the-vocabulary = {
        expr =
          builtins.deepSeq
            (genScope.mkRoots {
              parentGraph = genScope.graph.node "n";
              kindById.n = "host";
            }).nodes
            null;
        expectedError = {
          type = "ThrownError";
          msg = exactly ''gen-scope.mkRoots: `kindById` declares kind(s) ["host"] but no `kinds` registry was supplied. A kind is a name in a registered vocabulary, not a free string: without the registry there is no order for the kinds to be ranked in, so nothing can say that an expansion descends and every spelling is its own kind. Register them with `mkKinds` and pass the result as `kinds`, or declare no kinds.'';
        };
      };

      test-a-spelling-the-registry-does-not-carry-is-named = {
        expr =
          builtins.deepSeq
            (genScope.mkRoots {
              parentGraph = genScope.graph.node "n";
              kinds = genScope.mkKinds [ (genScope.mkKind { } "host") ];
              kindById.n = "gost";
            }).nodes
            null;
        expectedError = {
          type = "ThrownError";
          msg = exactly ''gen-scope.mkRoots: `kindById` declares kind(s) ["gost"] that the supplied `kinds` registry does not carry. An unregistered kind has no rank, so nothing can decide whether an expansion into or out of it descends — register the kind, or use one that is registered.'';
        };
      };

      # A hand-written spawn attribute is refused at the ENTRY, before any node resolves, because it
      # is a statement about the whole program rather than about one node.
      test-a-hand-written-spawn-attribute-names-where-the-declaration-belongs = {
        expr = runWith (lowHigh (_self: _id: { })) {
          derived-children = _self: _id: { };
        };
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.eval: `attributes` declares `derived-children` directly. A node expansion is declared on the KIND it expands FROM — `mkKind { spawns.<label> = { produced = \"<kind>\"; builder = self: id: …; }; }` — so that the produced kind is a registered name below its host's own and the descent is settled before anything fires. Written as a bare attribute the produced kind is whatever the body returns, which is a choice made at firing time and one nothing can check. Move the builder onto its host kind's `spawns`.";
        };
      };

      # A builder writing `kind` is the only way a firing-time kind choice could still be attempted,
      # and the message says which host, which produced kind and which child — the three coordinates
      # an author needs to find the line.
      test-a-builder-choosing-its-childs-kind-is-refused-by-name = {
        expr = runWith (lowHigh (
          _self: id: {
            "${id}-c" = {
              id = "${id}-c";
              parent = id;
              kind = "low";
              decls = { };
            };
          }
        )) { };
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: kind 'high' spawns 'low' and its builder returned a child 'h-c' carrying its own `kind`. A spawn does not choose its child's kind: the kind is the one its entry declares as `produced`, and the substrate stamps it from there — a kind chosen while the spawn fires is one nothing can have checked descends. Drop the field.";
        };
      };

      # The route that skips the constructor's door: a scope record assembled by hand carries nodes
      # nothing validated, so the spawn channel refuses the unregistered kind where it reads it.
      test-a-hand-built-scope-with-an-unregistered-kind-is-refused = {
        expr =
          builtins.deepSeq
            (genScope.eval { }
              {
                children = _self: _id: { };
                imports = _self: _id: [ ];
              }
              {
                nodes.n = {
                  id = "n";
                  parent = null;
                  kind = "ghost";
                  decls = { };
                };
                nodeOrder = [ "n" ];
                kinds = genScope.mkKinds [ (genScope.mkKind { } "high") ];
              }
            ).allNodes
            null;
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: node 'n' carries kind 'ghost', which the supplied registry does not carry. A node's kind is a name in a registered vocabulary — register it with `mkKinds`, or build the scope through `mkRoots`, which refuses an unregistered kind at the door.";
        };
      };
    };

  # ── THE INTERPRETATION'S REFUSALS, WHERE THEIR CONTENT LIVES ──
  # `ci/tests/interpretation.nix` asserts THAT each of these fires, which is a boolean `tryEval`
  # can read. WHICH one fired is a claim about the message, and four booleans are equally satisfied
  # by a constructor with one refusal in it — so the text is asserted here.
  #
  # ★ THE INCONSISTENCY REFUSAL IS THE ONE THAT MATTERS MOST, because it is the primary's own
  # requirement rather than a validation convention: VGRS Definition 2.4 makes a partial
  # interpretation a CONSISTENT set of literals, so admitting a violation would mean the engine
  # computed over something that paper's theorems do not quantify over. A refusal naming neither
  # the atom nor the two verdicts sends a caller back to find them.
  config.flake.testsError.interpretation-refusals =
    let
      solveWith =
        interpretation: (genScope.wellFoundedModel interpretation (genScope.mkProgram [ ])).trueAtoms;
    in
    {
      test-an-inconsistent-interpretation-names-the-atom-and-both-verdicts = {
        expr = solveWith [
          {
            atom = "x";
            verdict = "true";
          }
          {
            atom = "x";
            verdict = "false";
          }
        ];
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: the interpretation is INCONSISTENT — 'x' is carried with verdicts 'true' and 'false', and Van Gelder, Ross & Schlipf 1991 Definition 2.4 makes a partial interpretation a CONSISTENT set of literals";
        };
      };

      test-a-missing-verdict-names-the-atom-and-refuses-the-default = {
        expr = solveWith [ { atom = "x"; } ];
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: the carried atom 'x' has no verdict, and a carried atom with no verdict is REFUSED rather than defaulted — 'absent means false' is the exact substitution this parameter exists to prevent";
        };
      };

      test-an-unknown-entry-field-is-named = {
        expr = solveWith [
          {
            atom = "x";
            verdict = "true";
            why = "no";
          }
        ];
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: the interpretation entry for 'x' carries the unknown field(s) 'why' — an entry is { atom, verdict } and nothing else";
        };
      };

      test-a-verdict-outside-the-vocabulary-names-it-and-the-vocabulary = {
        expr = solveWith [
          {
            atom = "x";
            verdict = "maybe";
          }
        ];
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: the carried atom 'x' has verdict 'maybe', which is not one of 'true', 'undefined', 'false'";
        };
      };

      test-an-entry-with-no-atom-names-its-position = {
        expr = solveWith [ { verdict = "true"; } ];
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: interpretation entry 0 has no 'atom' field — an interpretation is a list of { atom, verdict }";
        };
      };
    };
}
