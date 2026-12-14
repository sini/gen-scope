{
  genScope,
  lib,
  ...
}:
let
  F = import ./_fixtures.nix { inherit genScope lib; };
  inherit (F)
    mkKind
    mkKinds
    mkClaim
    resolveClaims
    didThrow
    succeeds
    survivesWhnf
    subjA
    subjB
    cascadeKinds
    cascadeRun
    truncatedRun
    flattenedRun
    ;

  # ── FORGED KIND RECORDS: THE FIELDS THE RUN PROJECTS ──
  # `resolve`, `dedupKey` and `foldFragments` are read at five places in a run, each of them a projection
  # where no refusal can follow — a missing attribute is a type error, and `tryEval` does not hold
  # a type error. So `didThrow` reporting TRUE below is itself the evidence: it can only be true if
  # the failure is a named `throw`, which means the registry decided it while it was still data.
  #
  # ★ THE UNCLAIMED ROWS ARE THE SHARP ONES. Resource combination ranges over every REGISTERED
  # kind, because a kind nobody claimed must still report an empty entry — so one bare record
  # reaches a projection in a run that holds no claim of it at all.
  forgedKind =
    fields:
    {
      _type = "gen-scope/kind-declaration";
      name = "ghost";
      below = [ ];
    }
    // fields;
  # Every forged resolver PRODUCES a resource. Without that the fold path is never entered and the
  # `foldFragments` projection is never reached, so a probe over these would report a refusal it never
  # actually asked for.
  ghostResolve = _: _: { resources.ghostRes = "ran"; };
  withForged =
    fields: claimed:
    let
      registry = mkKinds [
        (mkKind {
          resolve = _: _: { resources.hostRes = "ran"; };
        } "host")
        (forgedKind fields)
      ];
    in
    resolveClaims { } registry (
      [
        (mkClaim {
          kind = "host";
          subject = subjA;
        })
      ]
      ++ (
        if claimed then
          [
            (mkClaim {
              kind = "ghost";
              subject = subjA;
            })
          ]
        else
          [ ]
      )
    );
  noResolve = {
    spawns = { };
    dedupKey = null;
    foldFragments = null;
  };
  noDedupKey = {
    resolve = ghostResolve;
    spawns = { };
    foldFragments = null;
  };
  noFold = {
    resolve = ghostResolve;
    spawns = { };
    dedupKey = _: "g";
  };
  wellFormedForged = {
    resolve = ghostResolve;
    spawns = { };
    nta = { };
    dedupKey = null;
    foldFragments = null;
    kindValue = null;
  };
  # The registry projects `spawns` off an entry exactly as it projects the others — a kind that
  # expands declares its produced kinds there — so a forged record missing it is the same defect
  # in the same class, and the control above is only a control while it carries the field.
  noSpawns = {
    resolve = ghostResolve;
    dedupKey = null;
    foldFragments = null;
  };
  # ── THE SECOND DOOR: A HAND-BUILT KIND-SET RECORD ──
  # A record carrying the kind-set token is handed to the run WHOLE — `mkKinds` is never called on
  # it, so no entry inside it has met the registration checks. The same four fields a run projects
  # are therefore just as absent here, and reached by the same code.
  #
  # ★ WHICH FIELDS A RUN ACTUALLY PROJECTS WAS ENUMERATED BY SUBSTITUTION, NOT BY READING THE
  # SOURCE: each field replaced in turn by a throw carrying its own name, so a form a scan has no
  # case for — `inherit (…)`, `getAttr`, a map over `attrValues` — fires exactly the same. Four
  # fire: `below`, `resolve`, `dedupKey`, `foldFragments`. `_type` and `name` do not.
  forgedEntry =
    fields:
    {
      _type = "gen-scope/kind-declaration";
      name = "unused";
    }
    // fields;
  # The same entry as a MINTED kind, which is what the pass-through door admits: the minted marker,
  # and the `depth` and `belowKinds` the fold writes, so the field arms are what answers.
  kindSetWithForged =
    fields:
    cascadeKinds
    // {
      kinds = cascadeKinds.kinds // {
        unused = forgedEntry fields // {
          _type = "gen-scope/kind";
          depth = 0;
          belowKinds = { };
        };
      };
    };
  # `unused` is registered and nothing claims it, so the unclaimed arm reaches it only through
  # resource combination — which ranges over every registered kind so an unclaimed one can report
  # an empty entry.
  withForgedKindSet =
    fields: claimed:
    resolveClaims { } (kindSetWithForged fields) (
      if claimed then
        [
          (mkClaim {
            kind = "unused";
            subject = subjA;
          })
        ]
      else
        [
          (mkClaim {
            kind = "leaf";
            subject = subjB;
          })
        ]
    );
  entryNoResolve = {
    below = [ ];
    spawns = { };
    dedupKey = null;
    foldFragments = null;
  };
  entryNoDedupKey = {
    below = [ ];
    resolve = ghostResolve;
    spawns = { };
    foldFragments = null;
  };
  entryNoFold = {
    below = [ ];
    resolve = ghostResolve;
    spawns = { };
    dedupKey = _: "g";
  };
  # `below` is read only where an emission is validated, so this entry must emit or the cell
  # reports a refusal it never asked for.
  entryNoBelow = {
    spawns = { };
    resolve = c: _: {
      claims = [
        (mkClaim {
          kind = "leaf";
          inherit (c) subject;
        })
      ];
    };
    dedupKey = null;
    foldFragments = null;
  };
  entryWellFormed = {
    below = [ ];
    resolve = ghostResolve;
    spawns = { };
    nta = { };
    dedupKey = null;
    foldFragments = null;
    kindValue = null;
  };
  entryNoSpawns = {
    below = [ ];
    resolve = ghostResolve;
    dedupKey = null;
    foldFragments = null;
  };
  # ── PRESENT BUT NOT APPLICABLE ──
  # A field that exists but cannot be applied is projected, then APPLIED, and applying a
  # non-function is a type error that `tryEval` does not hold. Same predicate as the missing-field
  # class, one scoping on.
  entryResolveNotCallable = entryWellFormed // {
    resolve = 42;
  };
  entryResolveIsAString = entryWellFormed // {
    resolve = "str";
  };
  entryDedupKeyNotCallable = entryWellFormed // {
    dedupKey = 42;
    foldFragments = _: es: (builtins.head es).value;
  };
  entryFoldNotCallable = entryWellFormed // {
    dedupKey = _: "g";
    foldFragments = 42;
  };
  # `isFunction` alone would refuse this, and it APPLIES — measured. A check that refused it would
  # be wrong about its own domain, which is the same defect as admitting what does not work.
  entryResolveIsAFunctor = entryWellFormed // {
    resolve = {
      __functor = _: _: _: { resources.ghostRes = "ran"; };
    };
  };
  # THE BOUND, ARMED. Applicable, applied, and still an uncatchable abort — because arity is not
  # decidable in this language. The cell asserts the bound rather than pretending it is closed.
  entryResolveWrongArity = entryWellFormed // {
    resolve = x: x;
  };
  # ── CARRYING `__functor` IS NOT BEING APPLICABLE ──
  # `v arg` on such a set evaluates `v.__functor v arg`, so what is applied is the ATTRIBUTE'S
  # VALUE. A `__functor` holding an integer aborts at the call site exactly as a bare integer does.
  entryFunctorHoldsAnInt = entryWellFormed // {
    resolve = {
      __functor = 42;
    };
  };
  entryFunctorHoldsAString = entryWellFormed // {
    resolve = {
      __functor = "s";
    };
  };
  entryFunctorNestedBad = entryWellFormed // {
    resolve = {
      __functor = {
        __functor = 42;
      };
    };
  };
  # A value whose application diverges: applying it applies it again, forever. Refusing it turns a
  # stack overflow into a named refusal.
  entryFunctorSelfReferential =
    let
      selfRef = {
        __functor = selfRef;
      };
    in
    entryWellFormed // { resolve = selfRef; };
  # A nested functor DOES apply — measured, it returns — so the door serves it.
  entryFunctorNestedWorking = entryWellFormed // {
    resolve = {
      __functor = {
        __functor = _: _: ghostResolve;
      };
    };
  };
  kindWith =
    fields:
    mkKinds [
      (mkKind {
        resolve = _: _: { resources.hostRes = "ran"; };
      } "host")
      (forgedEntry fields)
    ];
  runKindWith =
    fields:
    resolveClaims { } (kindWith fields) [
      (mkClaim {
        kind = "unused";
        subject = subjA;
      })
    ];
  runKindSetWith = fields: withForgedKindSet fields true;
in
{
  flake.tests.cascade-claims = {
    # ── THE FIELDS A RUN PROJECTS ARE DECIDED AT REGISTRATION, NOT AT THE PROJECTION ──
    # Six cells, one per field × claimed/unclaimed. `didThrow` can only report true here if the
    # refusal is a named `throw`: a missing attribute is a type error and `tryEval` does not hold
    # one, so under a construction that projects instead of deciding, these cells do not fail —
    # they take the runner down with them.
    test-kind-record-with-no-resolver-refused-when-claimed = {
      expr = didThrow (withForged noResolve true);
      expected = true;
    };
    test-kind-record-with-no-resolver-refused-when-nothing-claims-it = {
      expr = didThrow (withForged noResolve false);
      expected = true;
    };
    test-kind-record-with-no-dedupkey-refused-when-claimed = {
      expr = didThrow (withForged noDedupKey true);
      expected = true;
    };
    # ★ The widest one: resource combination ranges over every registered kind, so this record is
    # reached in a run that holds no claim of it.
    test-kind-record-with-no-dedupkey-refused-when-nothing-claims-it = {
      expr = didThrow (withForged noDedupKey false);
      expected = true;
    };
    test-kind-record-with-no-fold-refused-when-claimed = {
      expr = didThrow (withForged noFold true);
      expected = true;
    };
    test-kind-record-with-no-fold-refused-when-nothing-claims-it = {
      expr = didThrow (withForged noFold false);
      expected = true;
    };
    # CONTROL — the same forged shape carrying all three fields registers and runs, so the six
    # cells above are about the missing field and not about a marker the registry now rejects.
    test-control-a-forged-record-carrying-all-three-fields-runs = {
      expr = (withForged wellFormedForged true).resources.ghost;
      expected = {
        ghostRes = "ran";
      };
    };

    # ── THE SAME QUESTION ON THE DOOR THAT SKIPS REGISTRATION ──
    # A kind-set record is handed over whole, so nothing inside it met the registration checks.
    # Eight cells: four projected fields × claimed/unclaimed. `didThrow` reporting true is again
    # the evidence — a missing attribute is a type error and `tryEval` does not hold one.
    test-kind-set-entry-with-no-resolver-refused-when-claimed = {
      expr = didThrow (withForgedKindSet entryNoResolve true);
      expected = true;
    };
    test-kind-set-entry-with-no-resolver-refused-when-nothing-claims-it = {
      expr = didThrow (withForgedKindSet entryNoResolve false);
      expected = true;
    };
    test-kind-set-entry-with-no-dedupkey-refused-when-claimed = {
      expr = didThrow (withForgedKindSet entryNoDedupKey true);
      expected = true;
    };
    test-kind-set-entry-with-no-dedupkey-refused-when-nothing-claims-it = {
      expr = didThrow (withForgedKindSet entryNoDedupKey false);
      expected = true;
    };
    test-kind-set-entry-with-no-fold-refused-when-claimed = {
      expr = didThrow (withForgedKindSet entryNoFold true);
      expected = true;
    };
    test-kind-set-entry-with-no-fold-refused-when-nothing-claims-it = {
      expr = didThrow (withForgedKindSet entryNoFold false);
      expected = true;
    };
    # `spawns` joins the projected class: the evaluator reads it off a node's kind to expand that
    # node, so an entry without it is the same type error reached by a different consumer.
    test-a-forged-record-with-no-spawns-refused = {
      expr = didThrow (withForged noSpawns true);
      expected = true;
    };
    test-kind-set-entry-with-no-spawns-refused-when-claimed = {
      expr = didThrow (withForgedKindSet entryNoSpawns true);
      expected = true;
    };
    test-kind-set-entry-with-no-spawns-refused-when-nothing-claims-it = {
      expr = didThrow (withForgedKindSet entryNoSpawns false);
      expected = true;
    };
    test-kind-set-entry-with-no-below-refused-when-claimed = {
      expr = didThrow (withForgedKindSet entryNoBelow true);
      expected = true;
    };
    test-kind-set-entry-with-no-below-refused-when-nothing-claims-it = {
      expr = didThrow (withForgedKindSet entryNoBelow false);
      expected = true;
    };

    # ── APPLICABILITY IS DECIDED WHERE PRESENCE IS ──
    # Eight cells, four shapes × both doors. A field that exists but cannot be applied reproduces
    # the missing-field predicate exactly: read where no refusal follows, type error, no name.
    test-resolve-that-is-not-callable-refused-at-the-registration-door = {
      expr = didThrow (runKindWith entryResolveNotCallable);
      expected = true;
    };
    test-resolve-that-is-not-callable-refused-at-the-pass-through-door = {
      expr = didThrow (runKindSetWith entryResolveNotCallable);
      expected = true;
    };
    test-resolve-that-is-a-string-refused-at-the-registration-door = {
      expr = didThrow (runKindWith entryResolveIsAString);
      expected = true;
    };
    test-resolve-that-is-a-string-refused-at-the-pass-through-door = {
      expr = didThrow (runKindSetWith entryResolveIsAString);
      expected = true;
    };
    test-dedupkey-that-is-not-callable-refused-at-the-registration-door = {
      expr = didThrow (runKindWith entryDedupKeyNotCallable);
      expected = true;
    };
    test-dedupkey-that-is-not-callable-refused-at-the-pass-through-door = {
      expr = didThrow (runKindSetWith entryDedupKeyNotCallable);
      expected = true;
    };
    test-fold-that-is-not-callable-refused-at-the-registration-door = {
      expr = didThrow (runKindWith entryFoldNotCallable);
      expected = true;
    };
    test-fold-that-is-not-callable-refused-at-the-pass-through-door = {
      expr = didThrow (runKindSetWith entryFoldNotCallable);
      expected = true;
    };
    # CONTROL — a callable attribute set is NOT refused, at both doors. `isFunction` reports false
    # for it and this evaluator applies it, so a check written on `isFunction` alone would refuse
    # an input that works. These two cells are what stop that check from being written.
    test-control-a-functor-resolver-is-not-refused-at-either-door = {
      expr = [
        (succeeds (runKindWith entryResolveIsAFunctor))
        (succeeds (runKindSetWith entryResolveIsAFunctor))
      ];
      expected = [
        true
        true
      ];
    };

    # ── CARRYING `__functor` IS NOT BEING APPLICABLE ──
    # The attribute's VALUE is what gets applied, so a set carrying a non-function `__functor`
    # aborts at the same site a bare integer does. Refusing on the attribute's presence alone was
    # the same defect as `isFunction`, pointed the other way.
    test-functor-holding-an-int-refused-at-the-registration-door = {
      expr = didThrow (runKindWith entryFunctorHoldsAnInt);
      expected = true;
    };
    test-functor-holding-an-int-refused-at-the-pass-through-door = {
      expr = didThrow (runKindSetWith entryFunctorHoldsAnInt);
      expected = true;
    };
    test-functor-holding-a-string-refused-at-the-registration-door = {
      expr = didThrow (runKindWith entryFunctorHoldsAString);
      expected = true;
    };
    test-functor-holding-a-string-refused-at-the-pass-through-door = {
      expr = didThrow (runKindSetWith entryFunctorHoldsAString);
      expected = true;
    };
    test-functor-nesting-a-non-function-refused = {
      expr = didThrow (runKindWith entryFunctorNestedBad);
      expected = true;
    };
    # A value whose application diverges is refused at REGISTRATION instead of exhausting the call
    # depth. ★ ASSERTED AT WEAK HEAD NORMAL FORM, AND ON THE REGISTRY RATHER THAN ON A RUN, because
    # both of the obvious spellings are unfalsifiable: deep-forcing the registry walks the
    # self-reference forever, and running the cascade under a construction that ADMITTED this value
    # overflows the evaluator — which `tryEval` does not contain, so the cell would not fail, it
    # would vanish from the report along with everything after it. Forcing the registration chain
    # alone reaches the refusal and nothing else, so a construction that admits this value makes
    # this cell FAIL rather than disappear.
    test-self-referential-functor-refused-at-registration = {
      expr = survivesWhnf (kindWith entryFunctorSelfReferential);
      expected = false;
    };
    # A nested functor APPLIES, and the door admits what Nix applies: gen-prelude's `isApplicable`
    # walks the `__functor` chain under a fuel of 32 steps, so the self-referential value above is
    # refused and this one is served.
    test-a-nested-functor-that-applies-is-served = {
      expr = didThrow (runKindWith entryFunctorNestedWorking);
      expected = false;
    };
    # CONTROL — a hand-built kind-set record whose entries are well formed still passes through.
    # The pass-through is the door's whole purpose; the check is about what comes through it.
    test-control-a-hand-built-kind-set-with-sound-entries-runs = {
      expr = (withForgedKindSet entryWellFormed true).resources.unused;
      expected = {
        ghostRes = "ran";
      };
    };
    # CONTROL — the two hand-modified registries this suite already relies on still pass, so the
    # new check does not close the door the schedule and measure cells are measured through.
    test-control-the-hand-modified-registries-still-pass-the-door = {
      expr = [
        (succeeds truncatedRun.unrun)
        (succeeds flattenedRun.unrun)
      ];
      expected = [
        true
        true
      ];
    };

    # CONTROL — the ordinary door requires all three, so a cooperative caller pays nothing: a kind
    # declaring neither grouping nor merge still registers and still runs.
    test-control-a-constructed-kind-declaring-no-dedup-still-runs = {
      expr = cascadeRun.resources.leaf;
      expected = {
        at_0_0_0 = "id-a";
        at_0_1_0 = "id-a";
        at_1 = "id-b";
      };
    };
  };
}
