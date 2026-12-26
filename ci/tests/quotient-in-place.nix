# THE QUOTIENT TEST READ IN PLACE — the guard on its copies.
#
# `lib/eval.nix` writes the quotient test at each site that reads it, so an evaluation allocates no
# per-attribute set for it (THE QUOTIENT TEST, under `walkEntries`). Eight copies of one predicate
# agree only while someone keeps them in step, and these cells are what keeps them in step:
#
#   THE PIN. Every copy is found by its one spelling (`_fixtures/quotient-in-place.nix`), and every
#   read of a declaration's carrier through `runAttributes` is one of them, so a copy written any
#   other way (a misspelt field, `or false`, a test of `quotient` alone) leaves the count.
#
#   THE SITES. Each site in turn is planted with its `quotient` misspelt, in a copy of this tree's
#   `lib/eval.nix` made in the fixture (nothing is planted in `lib/`), and the cell names the
#   witnesses whose answer the plant changes. The site order is the source's. Every site moves one.
#
#    site  where                                   carried by
#     0    `evalAttr`'s host table (`hostVals`)     a message: `tests-error/quotient-in-place.nix`
#     1    both child kinds' `getHostAt` miss       a message on each branch
#     2    both child kinds' own `get`             `candidateChildOwnGet`, `childOwnGet`, `walkOwnGet`
#     3    `getNtaAt`'s co-located arm              `getNtaQuotient`
#     4    `getNtaAt`'s refusal                     `getNtaQuotient`
#     5    the accessor's `get`                     every raw read that reaches it
#     6    the accessor's `getRepresentative`       `rootGetRepresentative`
#     7    `evalDebug`'s `isQuotientAttr`           `debugGetQuotient`, `debugGetRepresentative`
#
#   THE READERS WITH NO COPY. A child's `getNta` and `ntaCursor` reads and the walk's reader `get` read only the
#   `nta` channel, the library's own declaration, which is never circular, so they carry no quotient
#   test: a copy there is one no witness could move. The cells below pin each premise: both
#   reads name `ntaChannel` itself; the walk's reader, planted with an assertion that its
#   own node is asked only for `ntaChannel`, moves no witness, while the opposite assertion moves the
#   walk (the control that the plant is reached); and a hand-written circular channel is refused
#   (its text: `tests-error/nta.nix`, `test-a-hand-written-nta-children-is-refused`).
{
  genScope,
  genGraph,
  genPreludeLib,
  genAlgebra,
  ...
}:
let
  fx = import ./_fixtures/quotient-in-place.nix {
    inherit
      genScope
      genGraph
      genPreludeLib
      genAlgebra
      ;
  };
  site = k: expected: {
    expr = fx.flips k;
    inherit expected;
  };
  refused = {
    ok = false;
  };
  representative = {
    ok = true;
    value = {
      _type = "gen-scope/quotient-representative";
      representative = 0;
    };
  };
in
{
  flake.tests."quotient-in-place" = {
    # ── THE PIN ──
    test-the-spelling-is-read-at-eight-sites = {
      expr = fx.sites;
      expected = 8;
    };
    test-each-site-reads-one-name = {
      expr = fx.namesAgree;
      expected = true;
    };
    test-the-names-each-site-reads = {
      expr = fx.siteNames;
      expected = [
        "a"
        "a"
        "a"
        "attrName"
        "attrName"
        "attrName"
        "attrName"
        "attrName"
      ];
    };
    # Every carrier read through `runAttributes` is a copy of the spelling: a copy written another
    # way reads the carrier and is not found by the spelling.
    test-every-carrier-read-is-the-spelling = {
      expr = fx.carrierReads;
      expected = fx.sites;
    };
    # The per-evaluation set the in-place reads replace is not bound again.
    test-no-per-evaluation-quotient-set = {
      expr = builtins.length (builtins.split "quotientAttrs" fx.source);
      expected = 1;
    };

    # ── THE WITNESSES ──
    # CONTROL: the fixture's copy of the evaluator answers as the library does, so a plant's change
    # is the plant's and not the copy's.
    test-the-unplanted-copy-answers-as-the-library = {
      expr = fx.stockBattery == fx.battery genScope;
      expected = true;
    };
    test-the-stock-answers = {
      expr = fx.stockBattery;
      expected = {
        candidateChildOwnGet = refused;
        childOwnGet = refused;
        debugGetQuotient = refused;
        debugGetRepresentative = representative;
        getNtaQuotient = refused;
        rootGetQuotient = refused;
        rootGetRepresentative = representative;
        walkOwnGet = refused;
        walkNodeIds = {
          ok = true;
          value = [
            "r"
            "nta:1:r3:sub1:g1:a"
            "nta:18:nta:1:r3:sub1:g1:a3:sub1:g1:k"
            "nta:1:r3:sub1:g1:b"
          ];
        };
      };
    };

    # ── THE SITES ──
    test-site-0-hostVals-moves-no-tryEval-witness = site 0 [ ];
    test-site-1-shared-getHostAt-moves-no-tryEval-witness = site 1 [ ];
    test-site-2-shared-own-get = site 2 [
      "candidateChildOwnGet"
      "childOwnGet"
      "walkOwnGet"
    ];
    test-site-2-candidate-only = {
      expr = fx.changes (fx.branchPlant 2 true);
      expected = [ "candidateChildOwnGet" ];
    };
    test-site-2-plain-only = {
      expr = fx.changes (fx.branchPlant 2 false);
      expected = [
        "childOwnGet"
        "walkOwnGet"
      ];
    };
    test-site-3-getNtaAt-co-located-arm = site 3 [ "getNtaQuotient" ];
    test-site-4-getNtaAt-refusal = site 4 [ "getNtaQuotient" ];
    test-site-5-accessor-get = site 5 [
      "candidateChildOwnGet"
      "childOwnGet"
      "rootGetQuotient"
      "walkOwnGet"
    ];
    test-site-6-accessor-getRepresentative = site 6 [ "rootGetRepresentative" ];
    test-site-7-evalDebug-isQuotientAttr = site 7 [
      "debugGetQuotient"
      "debugGetRepresentative"
    ];

    # ── THE READERS WITH NO COPY ──
    test-both-child-operations-test-only-the-channel = {
      expr = map fx.channelReads [
        "getNta = deferred[.]getNtaAt"
        "ntaCursor = deferred[.]cursorAt"
      ];
      expected = [
        1
        1
      ];
    };
    test-the-walk-reader-anchor-is-one-site = {
      expr = fx.walkAnchored;
      expected = true;
    };
    test-the-walk-reader-is-asked-only-for-the-channel = {
      expr = fx.walkOnlyChannel;
      expected = true;
    };
    # CONTROL: the plant above is reached — asserting the opposite moves the walk.
    test-control-the-walk-reader-plant-is-reached = {
      expr = fx.walkReached;
      expected = [ "walkNodeIds" ];
    };
    test-a-hand-written-circular-channel-is-refused = {
      expr = fx.handWrittenCircularChannel;
      expected = refused;
    };
  };
}
