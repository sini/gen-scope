{
  genScope,
  genPreludeLib,
  genGraph,
  ...
}:
let
  H = import ./_helpers.nix { inherit genScope genPreludeLib; };
  inherit (H)
    mkKind
    mkKinds
    mkClaim
    resolveClaims
    exactly
    subjA
    ;

  inherit (genScope) folds;
  # The fold vocabulary takes contributor edges `[ { site; value; } ]`: a bare fragment list, sited
  # `s0`, `s1`, … in list order.
  sited =
    vs:
    builtins.genList (i: {
      site = "s${toString i}";
      value = builtins.elemAt vs i;
    }) (builtins.length vs);
  # A checker in gen-types' contract (`verify : value -> null | string`), written by shape: the fold
  # vocabulary reads `verify` and nothing else, and gen-scope takes no gen-types input.
  intChecker = {
    verify =
      v:
      if builtins.isInt v then
        null
      else
        "expected type 'int' but value ${builtins.toJSON v} is of type '${builtins.typeOf v}'";
  };
  endpointChecker = {
    verify =
      v:
      if builtins.isInt (v.port or null) then
        null
      else
        "in member 'port': expected type 'int' but value ${builtins.toJSON v.port} is of type '${builtins.typeOf v.port}'";
  };
  # ── FRAGMENTS FOR THE FOLD PRECONDITIONS ──
  # Two fragments carrying functions, built as DISTINCT values: two literals share no value slot,
  # so the comparison between them is decided by structure and reaches the arm under test.
  fnA = {
    gen = _: "a";
  };
  fnB = {
    gen = _: "b";
  };
  # ── THE SCAN'S STOPPING RULE, WHICH ONLY A MESSAGE CAN REPORT ──
  # The evaluator compares by store path under a CONJUNCTION — the derivation marker AND an
  # `outPath` — so the fixtures vary both terms. With both, the fold reaches its COMPARISON and the
  # conflict renders each fragment by its path. With either one missing, the comparison would be
  # decided field by field, functions included, so the fold refuses first.
  #
  # Why the text and not `tryEval`: for the marker-less pair BOTH outcomes throw — a fold that
  # admitted them would report a conflict between two fragments that render IDENTICALLY, which is a
  # throw and a useless one — so only the message says which fired.
  drvA = {
    type = "derivation";
    outPath = "/nix/store/aaaa";
    passthru = _: 1;
  };
  drvB = {
    type = "derivation";
    outPath = "/nix/store/bbbb";
    passthru = _: 2;
  };
  bareA = {
    outPath = "/nix/store/aaaa";
    passthru = _: 1;
  };
  bareA2 = {
    outPath = "/nix/store/aaaa";
    passthru = _: 2;
  };
  markerOnly1 = {
    type = "derivation";
    passthru = _: 1;
  };
  markerOnly2 = {
    type = "derivation";
    passthru = _: 2;
  };
  # Marker and `outPath` both present, and the path's VALUE is a function — which both readers need
  # and neither can use. The refusal names `outPath` itself, which is what distinguishes this term
  # of the rule from the two above it.
  fnPath1 = {
    type = "derivation";
    outPath = _: 1;
    passthru = _: 1;
  };
  fnPath2 = {
    type = "derivation";
    outPath = _: 2;
    passthru = _: 2;
  };
  # The comparison WITHOUT its precondition, built here to be measured and never used. It is what
  # the fold did before, and its failure is an error of a different CLASS: a `TypeError` from the
  # diagnostic's own `toJSON`, which no `tryEval` holds and which names neither fold nor key.
  unguardedSame =
    key: vs:
    if builtins.all (v: v == builtins.head vs) vs then
      builtins.head vs
    else
      throw "unguarded.same: conflicting values for key '${key}': ${builtins.toJSON vs}";
in
{
  # ── THE FOLD PRECONDITIONS, EACH BY ITS OWN TEXT ──
  # A fold's precondition refusal has to name the fold, the key AND the contributor whose fragment
  # it is, because the caller's fragments all arrived through one call and a message that says only
  # "a fragment" sends them looking through the group by hand. Reachability is asserted in
  # `tests/folds.nix`; these cells are what makes "refuses by name" a claim about anything. The
  # fragments are written as a bare list and sited `s0`, `s1`, … in list order (`sited`).
  config.flake.testsError.folds-refusals = {
    test-same-names-the-fold-the-key-and-the-function-site = {
      expr = folds.same "k" (sited [
        fnA
        fnB
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.same: key 'k' has the fragment from s0, at .gen carrying a function — `==` is not an equivalence over function-bearing values, so whether these fragments agree is not a question this fold can answer";
      };
    };

    # The scan did not descend into a MARKED derivation: the fold reached its comparison, and the
    # conflict renders each fragment by its path. Had the scan descended, this would be the guard's
    # message instead — which is exactly what the next cell asserts for the unmarked pair.
    test-same-conflict-renders-derivations-by-their-paths = {
      expr = folds.same "k" (sited [
        drvA
        drvB
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.same: conflicting values for key 'k': [{\"site\":\"s0\",\"value\":\"/nix/store/aaaa\"},{\"site\":\"s1\",\"value\":\"/nix/store/bbbb\"}]";
      };
    };
    # ★ THE SAME SHAPE WITHOUT THE MARKER IS THE GUARD'S, AND THIS IS THE CELL THAT SAYS WHICH.
    # These two share a store path, so a fold that stopped at `outPath` would compare them field by
    # field, decide FALSE on their differing functions, and report a conflict whose two rendered
    # values are the same string — an answer naming a difference the caller cannot see. The
    # evaluator's shortcut is the marker, so the scan's is too.
    test-a-store-path-without-the-derivation-marker-is-refused-by-name = {
      expr = folds.same "k" (sited [
        bareA
        bareA2
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.same: key 'k' has the fragment from s0, at .passthru carrying a function — `==` is not an equivalence over function-bearing values, so whether these fragments agree is not a question this fold can answer";
      };
    };

    test-mergeattrs-names-the-fragment-type-and-site = {
      expr = folds.mergeAttrs "k" (sited [
        { a = 1; }
        (_: "not a fragment")
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.mergeAttrs: key 'k' has a fragment from s1 that is a lambda rather than an attribute set";
      };
    };

    test-bykey-names-the-fragment-type-and-site = {
      expr = folds.byKey { gen = folds.same; } "k" (sited [ (_: "not a fragment") ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.byKey: key 'k' has a fragment from s0 that is a lambda rather than an attribute set";
      };
    };

    # ★ AND THE MARKER WITHOUT A PATH IS REFUSED TOO, WHICH IS THE OTHER TERM OF THE CONJUNCTION.
    # The evaluator's shortcut needs both, so these are compared field by field and their conflict
    # message would be assembled by a `toJSON` that ABORTS on the functions inside them. This cell
    # asserting the GUARD's text is what says the scan entered them; a fold that skipped them on the
    # marker alone would not fail this cell, it would end the evaluation.
    test-a-derivation-marker-without-a-store-path-is-refused-by-name = {
      expr = folds.same "k" (sited [
        markerOnly1
        markerOnly2
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.same: key 'k' has the fragment from s0, at .passthru carrying a function — `==` is not an equivalence over function-bearing values, so whether these fragments agree is not a question this fold can answer";
      };
    };

    # ★ AND THE THIRD TERM, WHOSE POSITION IS ITS OWN EVIDENCE. The refusal points at `[0].outPath`
    # rather than at the interior, so this cell says the scan entered the fragment AND found the
    # defect in the path itself — the one term a marker-and-presence rule reports as satisfied.
    test-a-store-path-that-is-not-a-string-is-refused-by-name = {
      expr = folds.same "k" (sited [
        fnPath1
        fnPath2
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.same: key 'k' has the fragment from s0, at .outPath carrying a function — `==` is not an equivalence over function-bearing values, so whether these fragments agree is not a question this fold can answer";
      };
    };

    # ★ A PATH IS REFUSED ON ITS OWN GROUND, AND THE MESSAGE IS WHERE THAT SHOWS. These fragments
    # carry NO function, so a refusal naming one would mean the fold found something that is not
    # there; what it names instead is the path, and the reason it gives is about REPORTING rather
    # than about comparing — which is the half of the property this term belongs to.
    test-a-path-is-refused-on-its-own-ground = {
      expr = folds.same "k" (sited [
        { a = /x; }
        { a = /y; }
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.same: key 'k' has the fragment from s0, at .a carrying a path — reporting a conflict over it would either abort on a path that is not there or copy the caller's path into the store, and a message explaining a refusal may do neither";
      };
    };

    # ── THE KEY, WHICH IS REFUSED BEFORE ANY MESSAGE IS BUILT ──
    # The refusal names the fold, because a caller with five folds in one spec learns nothing from a
    # message that names only the vocabulary.
    test-same-names-itself-when-the-key-is-not-a-string = {
      expr = folds.same 42 (sited [
        1
        2
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.same: `key` is a int rather than a string — every refusal this fold can raise names the key, so a key that cannot be rendered ends the evaluation in place of the refusal that was owed";
      };
    };
    # ★ `list` RAISES NOTHING ELSE AT ALL, and it still decides its key: the signature belongs to
    # the vocabulary, so the member with no diagnostics of its own is exactly the one where silent
    # acceptance would make the shared contract untrue.
    test-list-names-itself-when-the-key-is-not-a-string = {
      expr = folds.list [ "not a key" ] (sited [ 1 ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.list: `key` is a list rather than a string — every refusal this fold can raise names the key, so a key that cannot be rendered ends the evaluation in place of the refusal that was owed";
      };
    };

    # ── `set` AND `mergeAttrsDeep` ──
    # `set`'s function refusal is `same`'s sentence under its own name; its PATH refusal carries the
    # plain-data ground, because `set` never reports a conflict. The deep merge's leaf refusals name
    # the deep merge, never `same`, with the contributors' sites at the full key.
    test-set-names-itself-when-the-key-is-not-a-string = {
      expr = folds.set 1 (sited [ ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.set: `key` is a int rather than a string — every refusal this fold can raise names the key, so a key that cannot be rendered ends the evaluation in place of the refusal that was owed";
      };
    };
    test-set-refuses-a-function-bearing-fragment-on-sames-ground = {
      expr = folds.set "k" (sited [ { f = _: 1; } ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.set: key 'k' has the fragment from s0, at .f carrying a function — `==` is not an equivalence over function-bearing values, so whether these fragments agree is not a question this fold can answer";
      };
    };
    test-set-refuses-a-path-on-the-plain-data-ground = {
      expr = folds.set "k" (sited [ { p = ../tests-error.nix; } ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.set: key 'k' has the fragment from s0, at .p carrying a path — a path in a fragment is not plain data, and the construction this library names for that class makes such a fragment inexpressible, so it is refused where it sits rather than deduplicated";
      };
    };
    test-set-refuses-a-non-string-collapse-that-would-lose-an-edge = {
      expr =
        let
          a = builtins.toFile "folds-ctx-a" "a";
        in
        folds.set "k" (sited [
          [ (builtins.unsafeDiscardStringContext a) ]
          [ a ]
        ]);
      expectedError = {
        type = "ThrownError";
        msg =
          "^"
          + genPreludeLib.escapeRegex "gen-scope.folds.set: the fold at key 'k' collapses a non-string datum from s0 with 1 `==`-equal twin(s) whose store dependencies it does not carry ("
          + ".*-folds-ctx-a"
          + genPreludeLib.escapeRegex "); a collapse keeps its twins' dependency edges, and only a string can carry the union"
          + "$";
      };
    };
    # `same` is a collapse too (ADR-0034): agreeing lists that would lose an edge are refused in
    # `same`'s own name, naming the key, the kept fragment's site and the lost path.
    test-same-refuses-a-non-string-collapse-that-would-lose-an-edge = {
      expr =
        let
          a = builtins.toFile "folds-ctx-a" "a";
        in
        folds.same "k" (sited [
          [ (builtins.unsafeDiscardStringContext a) ]
          [ a ]
        ]);
      expectedError = {
        type = "ThrownError";
        msg =
          "^"
          + genPreludeLib.escapeRegex "gen-scope.folds.same: the fold at key 'k' collapses a non-string datum from s0 with 1 `==`-equal twin(s) whose store dependencies it does not carry ("
          + ".*-folds-ctx-a"
          + genPreludeLib.escapeRegex "); a collapse keeps its twins' dependency edges, and only a string can carry the union"
          + "$";
      };
    };
    test-mergeAttrsDeep-names-itself-when-the-key-is-not-a-string = {
      expr = folds.mergeAttrsDeep 1 (sited [ ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.mergeAttrsDeep: `key` is a int rather than a string — every refusal this fold can raise names the key, so a key that cannot be rendered ends the evaluation in place of the refusal that was owed";
      };
    };
    test-mergeAttrsDeep-refuses-a-non-attrs-fragment = {
      expr = folds.mergeAttrsDeep "k" (sited [
        { }
        1
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.mergeAttrsDeep: key 'k' has a fragment from s1 that is a int rather than an attribute set";
      };
    };
    test-mergeAttrsDeep-refuses-a-leaf-conflict-at-the-full-key = {
      expr = folds.mergeAttrsDeep "k" (sited [
        { deploy.nodes.h1.hostname = "a"; }
        { deploy.nodes.h1.hostname = "b"; }
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.mergeAttrsDeep: conflicting values for key 'k.deploy.nodes.h1.hostname': [{\"site\":\"s0\",\"value\":\"a\"},{\"site\":\"s1\",\"value\":\"b\"}]";
      };
    };
    # The contributor named is the one at the key, not the fragment list's first: `s0` does not
    # contribute to `a`, so the refused leaf is `s1`'s.
    test-mergeAttrsDeep-refuses-a-function-leaf-among-the-contributors = {
      expr = folds.mergeAttrsDeep "k" (sited [
        { b = 1; }
        { a = _: 1; }
        { a = _: 1; }
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.mergeAttrsDeep: the value from s1, among the contributors at key 'k.a', carries a function — `==` is not an equivalence over function-bearing values, so whether these fragments agree is not a question this fold can answer";
      };
    };
    test-mergeAttrsDeep-refuses-a-namespace-beside-a-leaf = {
      expr = folds.mergeAttrsDeep "k" (sited [
        { a.x = 1; }
        { a = 2; }
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.mergeAttrsDeep: the contributors at key 'k.a' hold an attribute set from s0 beside a leaf from s1; a namespace and a value have no merge rule between them";
      };
    };
    test-mergeAttrsDeep-refuses-a-leaf-collapse-that-would-lose-an-edge = {
      expr =
        let
          a = builtins.toFile "folds-ctx-a" "a";
        in
        folds.mergeAttrsDeep "k" (sited [
          { x = [ (builtins.unsafeDiscardStringContext a) ]; }
          { x = [ a ]; }
        ]);
      expectedError = {
        type = "ThrownError";
        msg =
          "^"
          + genPreludeLib.escapeRegex "gen-scope.folds.mergeAttrsDeep: the leaf at key 'k.x' collapses a non-string datum contributed from s0, s1 with 1 `==`-equal twin(s) whose store dependencies it does not carry ("
          + ".*-folds-ctx-a"
          + genPreludeLib.escapeRegex "); a collapse keeps its twins' dependency edges, and only a string can carry the union"
          + "$";
      };
    };

    # ── LIVE CONTROL: WHAT THE PRECONDITION REPLACED, IN THE SAME INVOCATION ──
    # ★ The same fragments through the comparison without its precondition. It fails as a
    # `TypeError` from the diagnostic's own `toJSON` — a different CLASS from every refusal above,
    # holding no fold, no key and no position, and `tryEval` does not hold it at all. Without this
    # row the four cells above are consistent with a fold that always refused this input.
    test-control-the-unguarded-comparison-fails-as-a-type-error = {
      expr = unguardedSame "k" [
        fnA
        fnB
      ];
      expectedError = {
        type = "TypeError";
        msg = ".*cannot convert a function to JSON.*";
      };
    };

    # ── LIVE CONTROL: A FOLD THAT RETURNS ──
    # Without it the suite above is satisfied by a vocabulary that refuses everything.
    test-control-a-legal-fold-returns = {
      expr = folds.same "k" (sited [
        1
        1
      ]);
      expected = 1;
    };

    # ── CONTRIBUTOR EDGES: EACH REFUSAL NAMES ITS CONTRIBUTOR ──
    # A typed fold refuses the ill-typed fragment by the site of the contributor that wrote it.
    test-typed-names-the-ill-typed-fragments-site = {
      expr = folds.typed endpointChecker folds.list "endpoint" [
        {
          site = "root:r/box:b";
          value = {
            host = "b";
            port = 23;
          };
        }
        {
          site = "root:r/box:a";
          value = {
            host = "a";
            port = "22";
          };
        }
      ];
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.typed: key 'endpoint': fragment from root:r/box:a: in member 'port': expected type 'int' but value \"22\" is of type 'string'";
      };
    };
    # Two ill-typed fragments from two contributors: the first in pinned order is the one named.
    test-typed-names-the-first-ill-typed-fragment-in-pinned-order = {
      expr = folds.typed endpointChecker folds.list "endpoint" [
        {
          site = "root:r/box:b";
          value = {
            host = "b";
            port = "23";
          };
        }
        {
          site = "root:r/box:a";
          value = {
            host = "a";
            port = "22";
          };
        }
      ];
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.typed: key 'endpoint': fragment from root:r/box:b: in member 'port': expected type 'int' but value \"23\" is of type 'string'";
      };
    };
    # The fold under `typed` is handed the same edges, so its own refusal names sites too.
    test-typed-hands-its-fold-the-sited-edges = {
      expr = folds.typed intChecker folds.same "k" (sited [
        1
        2
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.same: conflicting values for key 'k': [{\"site\":\"s0\",\"value\":1},{\"site\":\"s1\",\"value\":2}]";
      };
    };
    test-typed-refuses-a-checker-without-verify = {
      expr = folds.typed { } folds.list;
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.typed: the checker carries no applicable `verify`";
      };
    };
    test-typed-refuses-a-checker-that-is-not-a-set = {
      expr = folds.typed 42 folds.list;
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.typed: the checker is a int rather than an attribute set carrying `verify`";
      };
    };
    test-typed-refuses-a-fold-that-cannot-be-applied = {
      expr = folds.typed intChecker 42;
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.typed: the fold is a int rather than an applicable fold";
      };
    };
    test-typed-refuses-a-verify-that-answers-neither-null-nor-a-string = {
      expr = folds.typed { verify = _: 42; } folds.list "k" (sited [ 1 ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.typed: key 'k': the checker's `verify` returned a int rather than null or a string, for the fragment from s0";
      };
    };
    # A reason envelope (`{ message; … }`, a gen-types primitive's) refuses with its message, as a string reason does
    test-typed-reads-a-reason-envelope-by-its-message = {
      expr = folds.typed {
        verify =
          v:
          if v == 1 then
            null
          else
            {
              message = "expected one";
              __toString = r: r.message;
            };
      } folds.list "k" (sited [ 2 ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.typed: key 'k': fragment from s0: expected one";
      };
    };
    # the same refusal through a string reason: the two forms read alike
    test-typed-reads-a-string-reason-as-before = {
      expr = folds.typed { verify = v: if v == 1 then null else "expected one"; } folds.list "k" (sited [
        2
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.typed: key 'k': fragment from s0: expected one";
      };
    };
    # a set that is no envelope (no `message`, or one that is not a string) stays the malformed answer
    test-typed-refuses-a-set-without-a-message = {
      expr = folds.typed { verify = _: { reason = "x"; }; } folds.list "k" (sited [ 1 ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.typed: key 'k': the checker's `verify` returned a set rather than null or a string, for the fragment from s0";
      };
    };
    test-typed-refuses-an-envelope-whose-message-is-not-a-string = {
      expr = folds.typed { verify = _: { message = 7; }; } folds.list "k" (sited [ 1 ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.typed: key 'k': the checker's `verify` returned a set rather than null or a string, for the fragment from s0";
      };
    };
    # At the cascade the site is the claim's identity, rendered as the cascade renders it.
    test-typed-at-the-cascade-names-the-claim = {
      expr =
        (resolveClaims { }
          (mkKinds [
            (mkKind {
              dedupKey = _: "g";
              foldFragments = folds.typed intChecker folds.list;
              resolve = c: _: { resources.port = c.port; };
            } "endpoint")
          ])
          [
            (mkClaim {
              kind = "endpoint";
              subject = subjA;
              port = 22;
            })
            (mkClaim {
              kind = "endpoint";
              subject = {
                id_hash = "id-b";
                name = "b-subject";
              };
              port = "22";
            })
          ]
        ).resources.endpoint.port;
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.typed: key 'port': fragment from claim at path [1]: expected type 'int' but value \"22\" is of type 'string'";
      };
    };
    test-one-names-every-contributor = {
      expr = folds.one "k" (sited [
        1
        2
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.one: key 'k' has 2 contributors, expected exactly 1: from s0, s1";
      };
    };
    test-mergeattrs-collision-names-the-contributors = {
      expr = folds.mergeAttrs "k" (sited [
        { a = 1; }
        { b = 2; }
        { a = 3; }
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.mergeAttrs: key 'k' collision on sub-key(s) [\"a\"], written by the fragments from s0, s2";
      };
    };
    test-bykey-undeclared-key-names-the-contributors = {
      expr = folds.byKey { gen = folds.same; } "k" (sited [
        { gen = "x"; }
        { rogue = 1; }
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.byKey: key 'k': fragment key 'rogue' not declared in the fold spec, written by the fragments from s1";
      };
    };
    # A sub-fold of `byKey` is handed the edges that define its key, so it names the same sites.
    test-a-bykey-sub-fold-names-the-contributors = {
      expr = folds.byKey { gen = folds.same; } "k" (sited [
        { }
        { gen = "x"; }
        { gen = "y"; }
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.same: conflicting values for key 'k.gen': [{\"site\":\"s1\",\"value\":\"x\"},{\"site\":\"s2\",\"value\":\"y\"}]";
      };
    };

    # ── THE DOOR: THE FRAGMENTS ARE EDGES, DECIDED WHERE THE KEY IS ──
    # A `site` is interpolated by every refusal, so a non-string one is refused at the door for the
    # key's reason, before any refusal could be built with it.
    test-a-non-string-site-is-refused-at-the-door = {
      expr = folds.list "k" [
        {
          site = 1;
          value = 1;
        }
      ];
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.list: key 'k': the fragment at fragment-list position [0] has a `site` that is a int rather than a string";
      };
    };
    # A caller still on the bare-value contract is refused by name, not read wrong.
    test-a-bare-value-is-refused-at-the-door = {
      expr = folds.one "c" [ 1 ];
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.one: key 'c': the fragment at fragment-list position [0] is not a { site; value; } record";
      };
    };
    test-fragments-that-are-not-a-list-are-refused-at-the-door = {
      expr = folds.list "k" {
        site = "a";
        value = 1;
      };
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.folds.list: key 'k': the fragments are a set rather than a list of { site; value; } records";
      };
    };
  };

  # ── THE SEAL'S GUARDED TRACE LOOKUP ──
  # `trace.<id>` selection on a missing id is the interpreter's own `attribute missing` abort —
  # uncatchable and naming neither the id nor the relation — so the seal's accessor carries a
  # guarded lookup that refuses BY NAME (ADR-0025 item 1), in the same message family as its
  # sibling `accessor.dependencies <missing>`. The clean arm (a present id answering the sealed
  # entry unchanged, and the `trace.<id> or default` opt-out) is in `tests/fold-equations.nix`.
  config.flake.testsError.fold-equations-refusals =
    let
      sealCtx = genScope.foldEquations { } {
        scope = genScope.mkRoots {
          kinds = genScope.mkKinds [ (genScope.mkKind { } "host") ];
          parentGraph = genScope.graph.edge {
            from = "kid";
            to = "top";
          };
          decls = {
            top = { };
            kid = { };
          };
          kindById = {
            top = "host";
            kid = "host";
          };
        };
        schedule = {
          equations = {
            children = {
              name = "children";
              kind = "nta";
              readsAttrs = [ ];
              stratum = "structural";
              compute = _self: _id: { };
            };
          };
        };
        parseParent = _: null;
        declaredDependencies = genGraph.mkDeclaredEdges {
          ghost = [ (genGraph.mkNodeRef (id: id == "top") "top") ];
        };
      };
    in
    {
      test-a-declared-read-does-not-admit-a-ghost-source = {
        expr = builtins.deepSeq (sealCtx.accessor.dependencies "ghost") true;
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: node 'ghost' not reachable from roots";
        };
      };
      test-the-seals-trace-lookup-on-a-missing-id-refuses-by-name = {
        expr = sealCtx.accessor.trace "ghost";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: no trace for node 'ghost' — node not reachable from roots";
        };
      };
    };
}
