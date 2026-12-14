{
  genScope,
  genPreludeLib,
  ...
}:
let
  H = import ./_helpers.nix { inherit genScope genPreludeLib; };
  inherit (H)
    exactly
    ;
in
{
  # ── THE STARTING SET'S CARRIER, AND WHY THE TWO ARMS OWE THE SAME SENTENCE ──
  # A starting set is a SET OF GROUND ATOMS, and the two arms disagreed about a value outside that
  # carrier rather than refusing it: the closure arm reads a member's NAME and rebuilds its answer
  # canonically, the round arm carries the VALUE through. On `seed = { a = 42; }` they returned
  # `{ a = true; q = true; }` and `{ a = 42; q = true; }` — and since the door routes on the
  # program, ADDING AN UNRELATED BINARY RULE changed a seeded atom's reported value. Neither the
  # termination argument nor the two-arm equivalence covers that, so the seed is refused.
  #
  # THREE OF THESE FOUR ARE ABOUT THE MESSAGE AND CANNOT BE BOOLEANS. That each refuses is in
  # `tests/least-model.nix` beside its live control. That the two arms refuse with the IDENTICAL
  # sentence is the property the defect made false, and `tryEval` discards exactly the text that
  # carries it.
  #
  # ★ THE FOURTH IS THE ORDERING CELL, and it is why a `success = false` cell would not do. A
  # directly bound closure arm holding a conjunctive program AND a bad seed is the ONLY call at
  # which the order of the two refusals is observable — the door never routes a conjunctive program
  # to that arm. Under a seed-first ordering that caller still gets a REAL REFUSAL; they just get
  # the wrong one, and are told nothing about why fixing the seed will not make this arm answer.
  config.flake.testsError.least-model-refusals =
    let
      # `q :- a.` — the smallest program whose answer moves with the starting set.
      unary = genScope.mkProgram [
        {
          head = "q";
          pos = [ "a" ];
        }
      ];
      # The same program plus an UNRELATED binary rule. That rule is the whole of the difference:
      # it mentions neither `a` nor `q`, and it is what routes the door to the round arm.
      conj = genScope.mkProgram [
        {
          head = "q";
          pos = [ "a" ];
        }
        {
          head = "z";
          pos = [
            "m"
            "n"
          ];
        }
      ];
      # The payload refusal is a function of the SEED ALONE, so the two arms owe the same string.
      # It is written once here for that reason and not to save a line: two literals would be
      # equally satisfied by two arms that refuse DIFFERENTLY, which is the shape this row closes.
      payloadRefusal = ''gen-scope: the seed carries a value on ["a"], the first of them a int. A starting set is a SET OF GROUND ATOMS and `true` is the only value a member takes, so a payload is REFUSED rather than canonicalised: the closure arm reads a member's NAME and the round arm carries its VALUE through, so the two compute different things about a value the carrier does not contain'';
    in
    {
      test-the-round-arm-refuses-a-seed-carrying-a-value = {
        expr = genScope.leastModelRounds {
          a = 42;
        } conj;
        expectedError = {
          type = "ThrownError";
          msg = exactly payloadRefusal;
        };
      };

      test-the-closure-arm-refuses-the-same-seed-with-the-same-message = {
        expr = genScope.leastModelUnary {
          a = 42;
        } unary;
        expectedError = {
          type = "ThrownError";
          msg = exactly payloadRefusal;
        };
      };

      # The non-set arm names the TYPE it received and the encoding it wanted. Before the guard this
      # raised the EVALUATOR's `expected a set but found a list`, which is a `TypeError` that
      # `tryEval` does not contain and no cell could observe.
      test-a-non-set-seed-is-refused-by-name = {
        expr = genScope.leastModelUnary [ "a" ] unary;
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: the seed is a list rather than a set of ground atoms — `lfp_{⊇S} T_P` is taken over subsets of the Herbrand base, and a starting set is written as an attribute set whose every value is `true`";
        };
      };

      # ★ THE ORDERING CELL. The same seed as the two above and a conjunctive program: the arm owes
      # the PROGRAM refusal, because fixing the seed would not make this arm answer.
      test-a-directly-bound-closure-arm-names-the-PROGRAM-before-the-seed = {
        expr = genScope.leastModelUnary {
          a = 42;
        } conj;
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: leastModelUnary is unary-only: the rule for 'z' has a positive body of arity 2";
        };
      };
    };

  # `whyModel`'s refusals: the program's (a negated body) and the annotation's (no value for a fact, a
  # zero, a non-attrset, a value that is not a set of witness sets, a key naming no fact). The live
  # control is
  # `engine-why-model.test-a-definite-program-answers`: the same door answers a definite program.
  config.flake.testsError.why-model-refusals = {
    test-a-negative-literal-is-refused-by-name = {
      expr = genScope.whyModel { } (
        genScope.mkProgram [
          {
            head = "p";
            neg = [ "q" ];
          }
        ]
      );
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: whyModel refuses the negative literal(s) [\"q\"] in the rule for 'p': why-provenance over a semiring is defined for definite programs only, and a negated body has no annotation";
      };
    };
    test-a-fact-with-no-annotation-is-refused-rather-than-defaulted = {
      expr = genScope.whyModel { } (genScope.mkProgram [ { head = "e1"; } ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: whyModel has no annotation for the fact(s) [\"e1\"]: a fact's why-provenance is the caller's to state, and defaulting it to [ [ ] ] would claim the empty instance as its witness";
      };
    };
    test-a-fact-annotated-zero-is-refused = {
      expr = genScope.whyModel { e1 = [ ]; } (genScope.mkProgram [ { head = "e1"; } ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: whyModel refuses the fact(s) [\"e1\"] annotated [ ] (zero): a fact with no witness would leave the derived set while leastModel keeps it";
      };
    };
    test-an-annotation-that-is-not-an-attrset-is-refused = {
      expr = genScope.whyModel [ ] (genScope.mkProgram [ { head = "e1"; } ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: whyModel's annotation is a list, not an attribute set of fact -> [ [ string ] ]";
      };
    };
    test-a-value-that-is-not-a-set-of-witness-sets-is-refused = {
      expr = genScope.whyModel { e1 = [ "e1" ]; } (genScope.mkProgram [ { head = "e1"; } ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: whyModel's annotation for [\"e1\"] is not a list of lists of strings: a why-provenance value is a set of witness sets";
      };
    };
    test-an-annotation-key-naming-no-fact-is-refused = {
      expr = genScope.whyModel {
        e1 = [ [ "e1" ] ];
        zz = [ [ "zz" ] ];
      } (genScope.mkProgram [ { head = "e1"; } ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: whyModel has an annotation for [\"zz\"], which the program states as no fact: an annotation names a fact's witness, and a key naming none would be silently ignored";
      };
    };
  };
}
