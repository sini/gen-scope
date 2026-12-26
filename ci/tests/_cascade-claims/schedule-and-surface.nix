{
  genScope,
  genPreludeLib,
  genAlgebra,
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
    succeeds
    subjA
    subjB
    pathKey
    cascadeKinds
    cascadeRun
    truncatedRun
    flattenedRun
    ;

  chainKinds = mkKinds [
    (mkKind {
      resolve = c: _: { resources.${pathKey c} = 0; };
    } "c0")
    (mkKind {
      below = [ "c0" ];
      resolve = c: _: {
        resources.${pathKey c} = 1;
        claims = [
          (mkClaim {
            kind = "c0";
            inherit (c) subject;
          })
        ];
      };
    } "c1")
    (mkKind {
      below = [ "c1" ];
      resolve = c: _: {
        resources.${pathKey c} = 2;
        claims = [
          (mkClaim {
            kind = "c1";
            inherit (c) subject;
          })
        ];
      };
    } "c2")
  ];
  chainRun = resolveClaims { } chainKinds [
    (mkClaim {
      kind = "c2";
      subject = subjA;
    })
  ];
  soloRun = resolveClaims { } cascadeKinds [
    (mkClaim {
      kind = "leaf";
      subject = subjB;
    })
  ];
  # ── (f) THE COMPOSITION PREDICATE ──
  # Domain: every registered kind, and for each, every one of its `below` names that is itself
  # registered — which is exactly the set an emission can name. Parameterised on the schedule so
  # the same predicate can be aimed at orders known to violate it.
  positionIn = schedule: stratum: genPreludeLib.indexOf schedule stratum;
  runsStrictlyLater =
    { schedule, kindSet }:
    builtins.all (
      k:
      builtins.all (b: positionIn schedule kindSet.depth.${b} > positionIn schedule kindSet.depth.${k}) (
        builtins.filter (b: kindSet.kinds ? ${b}) kindSet.kinds.${k}.below
      )
    ) (builtins.attrNames kindSet.kinds);
  # Read off the run rather than rebuilt here: a schedule the cell computed for itself would
  # answer about arithmetic, not about the order the loop actually visited.
  observedSchedule = run: lib.unique (map (c: c.stratum) run.trace.claims);
  # ── (g) THE COLLISION SET ──
  # `kindSetDefect` is the module's internal export, removed before the surface merge.
  cascadeNames = builtins.attrNames (
    removeAttrs
      (import ../../../lib/cascade.nix {
        prelude = genPreludeLib;
        algebra = genAlgebra;
      })
      [
        "kindSetDefect"
        "sameKindValue"
      ]
  );
  incumbentNames = builtins.filter (n: !(builtins.elem n cascadeNames)) (builtins.attrNames genScope);
  collidesWith = names: builtins.filter (n: builtins.elem n incumbentNames) names;
in
{
  flake.tests.cascade-claims = {
    # ── A MEASURE THAT IS NOT THE RELATION'S RANK STRANDS CLAIMS, AND THEY ARE NAMED ──
    # The marker vouches for provenance, not for agreement between `kinds`, `depth` and
    # `maxDepth`. What the run reports is what it SETTLED, so a claim it created and left is
    # named — the reading a stratum-membership proxy loses, because every stratum here is in the
    # schedule and the proxy would call the stranded claims scheduled.
    test-a-flattened-measure-strands-claims-and-names-them = {
      expr = map (i: i.kind) flattenedRun.unrun;
      expected = [
        "a"
        "b"
      ];
    };
    # The pair of readings a caller needs to tell the two cases apart: the kind's entry is empty
    # AND a claim of it is named. Under the proxy the first held and the second did not, which is
    # byte-identical to a kind nobody claimed.
    test-a-stranded-kind-is-empty-and-named-at-the-same-time = {
      expr = [
        (flattenedRun.resources.a == { })
        (builtins.elem "a" (map (i: i.kind) flattenedRun.unrun))
      ];
      expected = [
        true
        true
      ];
    };
    # A kind nobody claimed is empty and NOT named, which is what makes the pair discriminating.
    test-an-unclaimed-kind-is-empty-and-not-named = {
      expr = [
        (flattenedRun.resources.unused == { })
        (builtins.elem "unused" (map (i: i.kind) flattenedRun.unrun))
      ];
      expected = [
        true
        false
      ];
    };
    test-control-the-same-registry-built-properly-strands-nothing = {
      expr = [
        cascadeRun.unrun
        (builtins.attrNames cascadeRun.resources.a)
      ];
      expected = [
        [ ]
        [ "at_0_0" ]
      ];
    };

    # ── (e) THE SCHEDULE REACHES EVERY CLAIM ──
    test-unrun-is-empty-on-the-cascade-fixture = {
      expr = cascadeRun.unrun;
      expected = [ ];
    };
    test-unrun-is-empty-on-the-chain-fixture = {
      expr = chainRun.unrun;
      expected = [ ];
    };
    test-unrun-is-empty-on-a-single-leaf = {
      expr = soloRun.unrun;
      expected = [ ];
    };
    # A registry `maxDepth` that does not cover the measure is not read: the schedule comes off
    # the kinds, so nothing is stranded.
    test-a-stale-registry-maxdepth-strands-nothing = {
      expr = truncatedRun.unrun;
      expected = [ ];
    };
    test-armed-truncated-schedule-does-not-throw = {
      expr = succeeds truncatedRun;
      expected = true;
    };
    # And every stratum ran, the top one included.
    test-a-stale-registry-maxdepth-still-runs-every-stratum = {
      expr = map (c: c.kind) truncatedRun.trace.claims;
      expected = [
        "top"
        "a"
        "b"
        "a"
        "leaf"
        "leaf"
        "leaf"
      ];
    };

    # ── (f) A BACKWARD EMISSION IS UNCONSTRUCTIBLE ──
    # Every kind an emission can name is a registered member of the emitter's `below` set, and
    # every such kind sits strictly later in the run order. The schedule is read off the run.
    test-every-emission-nameable-kind-runs-strictly-later = {
      expr = runsStrictlyLater {
        schedule = observedSchedule cascadeRun;
        kindSet = cascadeKinds;
      };
      expected = true;
    };
    test-composition-holds-on-the-chain-fixture = {
      expr = runsStrictlyLater {
        schedule = observedSchedule chainRun;
        kindSet = chainKinds;
      };
      expected = true;
    };
    # ARMED, two ways: the predicate must reject the reverse of the order the run used, and must
    # reject an order that ascends the measure. Without these it is satisfied by any schedule at
    # all on a registry whose `below` sets happen to be empty.
    test-armed-the-reversed-order-fails-the-predicate = {
      expr = runsStrictlyLater {
        schedule = lib.reverseList (observedSchedule cascadeRun);
        kindSet = cascadeKinds;
      };
      expected = false;
    };
    test-armed-an-ascending-order-fails-the-predicate = {
      expr = runsStrictlyLater {
        schedule = [
          0
          1
          2
        ];
        kindSet = cascadeKinds;
      };
      expected = false;
    };
    # The order the run visited, so the three cells above are anchored to a stated sequence
    # rather than to whatever the fixture produced.
    test-the-observed-order-descends-the-measure = {
      expr = observedSchedule cascadeRun;
      expected = [
        2
        1
        0
      ];
    };
    # Global order across kinds, path-lexicographic within a stratum. ★ WHAT THIS DOES NOT COVER:
    # the comparator's prefix arm. Every different-length pair sorted together below differs at
    # index 0, so the length comparison is never the deciding branch — and no fixture can make it
    # one, because two paths are prefix-related only when one is an ancestor of the other and a
    # child is created after the round that resolves its parent has already chosen its items.
    test-claims-are-emitted-in-global-schedule-order = {
      expr = map (c: c.path) cascadeRun.trace.claims;
      expected = [
        [ 0 ]
        [
          0
          0
        ]
        [
          0
          1
        ]
        [
          0
          0
          0
        ]
        [
          0
          1
          0
        ]
        [ 1 ]
      ];
    };

    # ── ABSENCE MEANS NOT REGISTERED ──
    # A registered kind nothing claimed, and a claimed subject nothing wired, both keep an entry.
    # The controls beside them are what stop "everything is empty" from passing.
    test-registered-kind-with-no-claim-keeps-an-empty-entry = {
      expr = cascadeRun.resources.unused;
      expected = { };
    };
    test-control-a-claimed-kind-has-a-non-empty-entry = {
      expr = builtins.attrNames cascadeRun.resources.top;
      expected = [ "at_0" ];
    };
    test-an-unregistered-kind-name-is-absent-from-the-result = {
      expr = cascadeRun.resources ? nosuchkind;
      expected = false;
    };
    test-resources-are-total-on-the-registry = {
      expr = builtins.attrNames cascadeRun.resources;
      expected = builtins.attrNames cascadeKinds.kinds;
    };
    test-subject-with-no-wiring-keeps-its-entry = {
      expr = cascadeRun.wiring."id-b".byKind;
      expected = { };
    };
    test-subject-with-no-wiring-keeps-its-subject = {
      expr = cascadeRun.wiring."id-b".subject;
      expected = subjB;
    };
    test-control-a-wired-subject-has-a-non-empty-bykind = {
      expr = builtins.attrNames cascadeRun.wiring."id-a".byKind;
      expected = [ "a" ];
    };
    test-the-wiring-trace-is-total-on-the-same-domain = {
      expr = builtins.attrNames cascadeRun.trace.wiring;
      expected = builtins.attrNames cascadeRun.wiring;
    };
    test-the-resource-trace-is-total-on-the-same-domain = {
      expr = builtins.attrNames cascadeRun.trace.resources;
      expected = builtins.attrNames cascadeRun.resources;
    };
    test-a-subject-no-claim-named-is-absent-from-the-wiring = {
      expr = cascadeRun.wiring ? "id-never";
      expected = false;
    };

    # ── (g) THE RENAMED SURFACE AGAINST THE LIBRARY IT LANDS IN ──
    # The comparand is the library's exports MINUS this module's own, so the check is about what
    # was already there and not about the names this module just added.
    test-the-renamed-surface-collides-with-nothing = {
      expr = collidesWith [
        "mkClaim"
        "resolveClaims"
        "Claim"
      ];
      expected = [ ];
    };
    # ARMED: the predicate fires on names that ARE in the comparand, so an empty result above is
    # a measurement rather than a predicate that could not match.
    test-armed-the-collision-predicate-fires = {
      expr = collidesWith [
        "resolve"
        "leastModel"
      ];
      expected = [
        "resolve"
        "leastModel"
      ];
    };
    # 89 rather than 80: the fold vocabulary, the two drivers, the minting entry and the cold fold
    # are each a module of their own, so `folds`, `stratify`, `ascend`, `mintStrata` and
    # `foldEquations` are part of the library's surface WITHOUT being one of this module's names —
    # which is exactly what an incumbent is. The figure is a baseline over the library's export
    # surface and re-derives whenever that surface grows. 89 rather than 87: `build-nodes.nix` now
    # also publishes `mintAttachmentId`/`parseParent`, the multi-parent attachment convention
    # `mkRoots`' own partial-function refusal recommends but did not, until now, ship. 93 rather
    # than 89: the `nta` channel publishes `mintNtaId`/`decodeNta` from `eval.nix` and
    # `childDepth`/`flattenChildren` from `structural.nix`. 92 rather than 93: `paramAttr` is
    # retired (R§10.1 carry note in `README.md`). 93 rather than 92: the
    # minting module publishes `argumentBinding` beside `mintStrata`.
    # 97 rather than 93: the calculus (`calculus.nix`) publishes `wellFormed`, `labelOrder`, `neron` and
    # `wfl` beside `resolve`, a name it takes over from the retired selector. 91 rather than 97:
    # `buildNodes` and the five retired resolution names are no published names. 71 rather than 91: the 21
    # algebraic-graph constructors publish as the one name `graph`.
    # One more for `whyModel`, which the engine publishes beside `leastModel`.
    test-the-comparand-is-the-library-without-this-module = {
      expr = builtins.length incumbentNames;
      expected = 76;
    };
    # Four doors. The doors are the registration and run entries and nothing else — the consumer
    # accessors that used to sit beside them reconstructed a list the run already computed, and the
    # run publishes it now, so reading one subject's wiring is an attribute lookup with no surface of
    # its own. `isKindSet` is retired: the entry guards decide the registry as a TYPE
    # (`kindSetDefect`), which stays internal. This cell is the module's inventory, and an export it
    # does not list is an export nothing measured.
    test-this-module-exports-exactly-its-four-names = {
      expr = cascadeNames;
      expected = [
        "mkClaim"
        "mkKind"
        "mkKinds"
        "resolveClaims"
      ];
    };
  };
}
