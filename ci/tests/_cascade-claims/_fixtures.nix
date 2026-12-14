# Shared fixtures for `ci/tests/_cascade-claims/*.nix`.
{ genScope, lib }:
let
  inherit (genScope)
    mkKind
    mkKinds
    mkClaim
    resolveClaims
    ;
  didThrow = e: !(builtins.tryEval (builtins.deepSeq e null)).success;
  succeeds = e: (builtins.tryEval (builtins.deepSeq e null)).success;
  # Weak head normal form only: an attribute set is already in it, so a refusal bound to a FIELD
  # of the returned record leaves this reporting success.
  survivesWhnf = e: (builtins.tryEval e).success;
  subjA = {
    id_hash = "id-a";
    name = "a-subject";
  };
  subjB = {
    id_hash = "id-b";
    name = "b-subject";
  };
  # ── THE CASCADE FIXTURE ──
  # A diamond over four strata-bearing kinds plus one that nothing ever claims, and two roots on
  # two subjects: the second subject is claimed and never wired, which is the case a result that
  # drops empty entries cannot express.
  pathKey = c: "at_" + lib.concatMapStringsSep "_" builtins.toString c._path;
  cascadeKindList = [
    (mkKind {
      resolve = c: _: { resources.${pathKey c} = c.subject.id_hash; };
    } "leaf")
    (mkKind {
      below = [ "leaf" ];
      resolve = c: _: {
        resources.${pathKey c} = "a";
        wiring.fromA = c._path;
        claims = [
          (mkClaim {
            kind = "leaf";
            inherit (c) subject;
          })
        ];
      };
    } "a")
    (mkKind {
      below = [ "leaf" ];
      resolve = c: _: {
        resources.${pathKey c} = "b";
        claims = [
          (mkClaim {
            kind = "leaf";
            inherit (c) subject;
          })
        ];
      };
    } "b")
    (mkKind {
      below = [
        "a"
        "b"
      ];
      resolve = c: _: {
        resources.${pathKey c} = "top";
        claims = [
          (mkClaim {
            kind = "a";
            inherit (c) subject;
          })
          (mkClaim {
            kind = "b";
            inherit (c) subject;
          })
        ];
      };
    } "top")
    (mkKind {
      resolve = _: _: { };
    } "unused")
  ];
  cascadeKinds = mkKinds cascadeKindList;
  cascadeRun = resolveClaims { } cascadeKinds [
    (mkClaim {
      kind = "top";
      subject = subjA;
    })
    (mkClaim {
      kind = "leaf";
      subject = subjB;
    })
  ];
  # ── (e) A STALE REGISTRY MAXIMUM ──
  # A registry record whose declared `maxDepth` does not cover its own measure. The run reads the
  # maximum off the kinds it holds and never off this field, so a schedule with a stratum missing
  # off the top is no longer constructible from a registry value, and this run is whole.
  truncatedKinds = cascadeKinds // {
    maxDepth = 1;
  };
  truncatedRun = resolveClaims { } truncatedKinds [
    (mkClaim {
      kind = "top";
      subject = subjA;
    })
    (mkClaim {
      kind = "a";
      subject = subjB;
    })
  ];
  # ── (d) THE REFUSAL SHAPES ──
  runWith = claims: resolveClaims { } cascadeKinds claims;
  # ── A REGISTRY WHOSE MEASURE IS NOT ITS RELATION'S RANK ──
  # The run reads each kind's own `depth`, and a minted kind updated with `//` keeps its tag, so a
  # `depth` written by hand is admitted where no resolved `below` compares it (nothing resolves
  # `top`). Flattened to the bottom stratum, `top` runs last and its emissions are created after
  # that round selected its items — so they are never resolved, while every stratum they carry IS
  # in the schedule. A run that derived "not run" from stratum membership would call them scheduled
  # and report their kinds as empty, which is byte-identical to a kind nobody claimed.
  flattenedKinds = cascadeKinds // {
    kinds = cascadeKinds.kinds // {
      top = cascadeKinds.kinds.top // {
        depth = 0;
      };
    };
  };
  flattenedRun = resolveClaims { } flattenedKinds [
    (mkClaim {
      kind = "top";
      subject = subjA;
    })
  ];
in
{
  inherit
    mkKind
    mkKinds
    mkClaim
    resolveClaims
    didThrow
    succeeds
    survivesWhnf
    subjA
    subjB
    pathKey
    cascadeKindList
    cascadeKinds
    cascadeRun
    truncatedKinds
    truncatedRun
    runWith
    flattenedKinds
    flattenedRun
    ;
}
