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
    subjA
    subjB
    cascadeKinds
    cascadeRun
    runWith
    ;

  emitsOutsideBelow = mkKinds [
    (mkKind {
      resolve = _: _: { };
    } "l")
    (mkKind {
      resolve = _: _: { };
    } "sibling")
    (mkKind {
      below = [ "l" ];
      resolve = c: _: {
        claims = [
          (mkClaim {
            kind = "sibling";
            inherit (c) subject;
          })
        ];
      };
    } "t")
  ];
  outsideBelowRun = resolveClaims { } emitsOutsideBelow [
    (mkClaim {
      kind = "t";
      subject = subjA;
    })
  ];
  legalEmissionRun = resolveClaims { } emitsOutsideBelow [
    (mkClaim {
      kind = "l";
      subject = subjA;
    })
  ];
  # A kind at the BOTTOM of the measure that emits anyway. Its emission is created in the last
  # round the schedule has, so nothing downstream selects it and no result field is built from
  # it: it is the one claim in a run that a construction forcing only what it reports would let
  # through. A leaf emitting anything is an error whether or not anyone was going to look.
  #
  # ★ THREE STRATA, NOT ONE. A single-kind registry has `maxDepth = 0`, so its only round is also
  # its last and "the last round" is not distinguished from "the only round" — a construction that
  # forced just the first round would pass. Here the emitter sits at the bottom of a three-deep
  # chain, so the round that strands its emission is the third of three.
  bottomEmitter = mkKinds [
    (mkKind {
      resolve = c: _: {
        resources.t0 = "ran";
        claims = [
          (mkClaim {
            kind = "t0";
            inherit (c) subject;
          })
        ];
      };
    } "t0")
    (mkKind {
      below = [ "t0" ];
      resolve = c: _: {
        resources.t1 = "ran";
        claims = [
          (mkClaim {
            kind = "t0";
            inherit (c) subject;
          })
        ];
      };
    } "t1")
    (mkKind {
      below = [ "t1" ];
      resolve = c: _: {
        resources.t2 = "ran";
        claims = [
          (mkClaim {
            kind = "t1";
            inherit (c) subject;
          })
        ];
      };
    } "t2")
  ];
  bottomEmissionRun = resolveClaims { } bottomEmitter [
    (mkClaim {
      kind = "t2";
      subject = subjA;
    })
  ];
  # The same three-stratum shape with the bottom kind emitting nothing: the control that says the
  # cells above are about the stranded emission and not about the fixture being broken.
  quietBottom = mkKinds [
    (mkKind {
      resolve = _: _: { resources.t0 = "ran"; };
    } "t0")
    (mkKind {
      below = [ "t0" ];
      resolve = c: _: {
        resources.t1 = "ran";
        claims = [
          (mkClaim {
            kind = "t0";
            inherit (c) subject;
          })
        ];
      };
    } "t1")
    (mkKind {
      below = [ "t1" ];
      resolve = c: _: {
        resources.t2 = "ran";
        claims = [
          (mkClaim {
            kind = "t1";
            inherit (c) subject;
          })
        ];
      };
    } "t2")
  ];
  quietBottomRun = resolveClaims { } quietBottom [
    (mkClaim {
      kind = "t2";
      subject = subjA;
    })
  ];
  # A registry holding a kind with no measure. Read where no refusal can follow it — a kind's
  # `depth` while a child is being built — so it must be decided as data.
  undepthedKinds = cascadeKinds // {
    kinds = cascadeKinds.kinds // {
      top = removeAttrs cascadeKinds.kinds.top [ "depth" ];
    };
  };
  nonIntegerDepth = cascadeKinds // {
    kinds = cascadeKinds.kinds // {
      top = cascadeKinds.kinds.top // {
        depth = "two";
      };
    };
  };
  # ── TWO GROUPS, ONE RESOURCE KEY ──
  # A kind with no `dedupKey` puts every claim in its own group, so two claims of that kind
  # writing one key have two authors and no merge rule between them.
  collidingKinds = mkKinds [
    (mkKind {
      resolve = _: _: { resources.same = "mine"; };
    } "dup")
  ];
  collisionRun = resolveClaims { } collidingKinds [
    (mkClaim {
      kind = "dup";
      subject = subjA;
    })
    (mkClaim {
      kind = "dup";
      subject = subjB;
    })
  ];
  singleContributorRun = resolveClaims { } collidingKinds [
    (mkClaim {
      kind = "dup";
      subject = subjA;
    })
  ];
  # The same two claims under a kind that DOES declare a grouping and a merge: one group, one
  # author, no collision. Without this the refusal above reads as "two claims of one kind is an
  # error", which it is not.
  foldedKinds = mkKinds [
    (mkKind {
      dedupKey = _: "one-group";
      foldFragments = _: es: builtins.concatStringsSep "+" (map (e: e.value) es);
      resolve = c: _: { resources.same = c.subject.id_hash; };
    } "dup")
  ];
  foldedRun = resolveClaims { } foldedKinds [
    (mkClaim {
      kind = "dup";
      subject = subjA;
    })
    (mkClaim {
      kind = "dup";
      subject = subjB;
    })
  ];
  # ── A HAND-BUILT CLAIM DECLARING A VIOLATION THE CONSTRUCTOR WOULD HAVE REFUSED ──
  # `mkClaim` now refuses a shadowing payload where the author is, so the run's own reserved-key
  # arm is reachable only through a record that did not come from it — which is exactly the class
  # the marker cannot vouch for, and exactly why that arm stays.
  handBuiltShadowingClaim = {
    _type = "gen-scope/claim";
    kind = "leaf";
    subject = subjA;
    _reserved = [ "_path" ];
  };
in
{
  flake.tests.cascade-claims = {
    # ── (d) THE FIVE REFUSALS ARE EACH REACHABLE ──
    # Reachability only: `tryEval` discards the message, so these five cells cannot tell one
    # refusal from another. The message discrimination is an exit-code sweep beside this suite.
    test-value-that-is-not-a-claim-refused = {
      expr = didThrow (runWith [
        {
          kind = "leaf";
          subject = subjA;
        }
      ]);
      expected = true;
    };
    test-unknown-kind-refused = {
      expr = didThrow (runWith [
        (mkClaim {
          kind = "nosuchkind";
          subject = subjA;
        })
      ]);
      expected = true;
    };
    # The run's arm, reached through a record the constructor did not build — the constructor
    # refuses this payload itself now, so a fixture built with `mkClaim` would exercise the
    # constructor and report the run's arm as covered when it was never entered.
    test-reserved-payload-key-refused = {
      expr = didThrow (runWith [ handBuiltShadowingClaim ]);
      expected = true;
    };
    test-subject-without-id-hash-refused = {
      expr = didThrow (runWith [
        (mkClaim {
          kind = "leaf";
          subject = {
            name = "no-identity";
          };
        })
      ]);
      expected = true;
    };
    test-emission-outside-the-below-set-refused = {
      expr = didThrow outsideBelowRun;
      expected = true;
    };
    # The registry that produces the refusal above is otherwise a working registry, so that cell
    # is about the emission and not about the fixture being broken.
    test-control-a-claim-of-a-registered-kind-resolves = {
      expr = succeeds legalEmissionRun;
      expected = true;
    };
    test-control-the-cascade-fixture-resolves = {
      expr = succeeds cascadeRun;
      expected = true;
    };
    # ★ THE REFUSAL NO REPORTED FIELD SELECTS. An emission made in the schedule's LAST round is
    # created after that round chose its items, so nothing downstream reads it and no result
    # field is built from it. Each field is forced ON ITS OWN below, because the property is
    # "every way into the result carries the run's refusals" and a cell that forced the whole
    # record would pass on a construction where only one field did.
    test-bottom-stratum-emission-refused-through-resources-alone = {
      expr = didThrow bottomEmissionRun.resources;
      expected = true;
    };
    test-bottom-stratum-emission-refused-through-wiring-alone = {
      expr = didThrow bottomEmissionRun.wiring;
      expected = true;
    };
    test-bottom-stratum-emission-refused-through-unrun-alone = {
      expr = didThrow bottomEmissionRun.unrun;
      expected = true;
    };
    test-bottom-stratum-emission-refused-through-the-trace-alone = {
      expr = didThrow bottomEmissionRun.trace;
      expected = true;
    };
    # The same three-stratum shape whose bottom kind emits nothing: each field returns. Without
    # it the four cells above are satisfied by a run that refuses everything.
    test-control-a-quiet-bottom-stratum-resolves-through-every-field = {
      expr = [
        (succeeds quietBottomRun.resources)
        (succeeds quietBottomRun.wiring)
        (succeeds quietBottomRun.unrun)
        (succeeds quietBottomRun.trace)
      ];
      expected = [
        true
        true
        true
        true
      ];
    };
    # And it is three strata deep, so "the last round" is not the same event as "the only round".
    test-control-the-bottom-emitter-fixture-is-three-strata-deep = {
      expr = quietBottom.maxDepth;
      expected = 2;
    };

    # ── THE ARGUMENTS' OWN SHAPE, DECIDED WHILE THEY ARE STILL DATA ──
    # `claims` is walked by index and a kind's `depth` entry is projected while a child is built.
    # Both are type errors on the wrong shape, and `tryEval` does not contain a type error — so
    # `didThrow` reporting true here is itself the evidence these are named refusals now.
    test-claims-that-are-not-a-list-refused = {
      expr = didThrow (resolveClaims { } cascadeKinds "not-a-list");
      expected = true;
    };
    test-registry-holding-a-kind-with-no-depth-refused = {
      expr = didThrow (
        resolveClaims { } undepthedKinds [
          (mkClaim {
            kind = "top";
            subject = subjA;
          })
        ]
      );
      expected = true;
    };
    test-registry-holding-a-kind-with-a-non-integer-depth-refused = {
      expr = didThrow (
        resolveClaims { } nonIntegerDepth [
          (mkClaim {
            kind = "top";
            subject = subjA;
          })
        ]
      );
      expected = true;
    };
    test-registry-that-is-not-a-kind-set-at-all-refused = {
      expr = didThrow (resolveClaims { } "nope" [ ]);
      expected = true;
    };
    test-control-a-well-formed-registry-and-an-empty-claim-list-resolve = {
      expr = succeeds (resolveClaims { } cascadeKinds [ ]);
      expected = true;
    };

    # ── ONE RESOURCE KEY, TWO AUTHORS ──
    # Under the refusal's absence the loser is `listToAttrs` first-wins: one contributor's
    # resource disappears with no diagnostic, which is the vanishing class behind a guard.
    test-resource-key-contributed-by-two-groups-refused = {
      expr = didThrow collisionRun;
      expected = true;
    };
    test-control-one-contributor-for-that-key-resolves = {
      expr = singleContributorRun.resources.dup.same;
      expected = "mine";
    };
    # A kind that declares a grouping and a merge puts both claims in ONE group, so there is one
    # author and no collision: the refusal is about ungrouped co-authorship, not about arity.
    test-control-two-claims-in-one-dedup-group-merge-instead-of-colliding = {
      expr = foldedRun.resources.dup.same;
      expected = "id-a+id-b";
    };
    test-control-the-merged-key-records-both-contributors = {
      expr = foldedRun.trace.resources.dup.same.claims;
      expected = [
        [ 0 ]
        [ 1 ]
      ];
    };
  };
}
