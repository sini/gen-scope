# THE QUOTIENT TEST READ IN PLACE — the guard on its copies.
#
# `lib/eval.nix` writes the quotient test at each site that reads it, so an evaluation allocates no
# per-attribute set for it (THE QUOTIENT TEST, under `walkEntries`). Thirteen copies of one predicate
# agree only while someone keeps them in step, and these cells are what keeps them in step:
#
#   THE PIN. Every copy is found by its one spelling (`_fixtures/quotient-in-place.nix`), and every
#   read of a declaration's carrier through `runAttributes` is one of them, so a copy written any
#   other way (a misspelt field, `or false`, a test of `quotient` alone) leaves the count.
#
#   THE SITES. Each site in turn is planted with its `quotient` misspelt, in a copy of this tree's
#   `lib/eval.nix` made in the fixture (nothing is planted in `lib/`), and the cell names the
#   witnesses whose answer the plant changes. The site order is the source's.
#
#    site  where                                   carried by
#     0    `evalAttr`'s host table (`hostVals`)     a message: `tests-error/quotient-in-place.nix`
#     1    a candidate child's `getHostAt` miss     a message: `tests-error/quotient-in-place.nix`
#     2    a candidate child's `getNta`             nothing: reached only at the `nta` channel
#     3    a candidate child's own `get`            `candidateChildOwnGet`
#     4    an `nta` child's `getHostAt` miss        a message: `tests-error/quotient-in-place.nix`
#     5    an `nta` child's `getNta`                nothing: reached only at the `nta` channel
#     6    an `nta` child's own `get`               `childOwnGet`, `walkOwnGet`
#     7    `getNtaAt`'s co-located arm              `getNtaQuotient`
#     8    `getNtaAt`'s refusal                     `getNtaQuotient`
#     9    the accessor's `get`                     every raw read that reaches it
#    10    the accessor's `getRepresentative`       `rootGetRepresentative`
#    11    the walk's reader `get`                  nothing: reached only at the `nta` channel
#    12    `evalDebug`'s `isQuotientAttr`           `debugGetQuotient`, `debugGetRepresentative`
#
#   Sites 2, 5 and 11 test a name that is only ever the `nta` channel: `getNta`'s two child copies
#   read `ntaChannel` itself, and the walk's reader is handed to `ntaEnumerated`, which reads
#   `ntaChannel` alone. That channel is the library's own declaration and never circular (a
#   hand-written one is refused: `tests-error/nta.nix`, `test-a-hand-written-nta-children-is-refused`),
#   so the quotient conjunct is constant there and no witness can tell a plant from the stock tree.
#   Their cells pin that no witness moves; a site that becomes reachable at another name flips one
#   and asks to be reclassified.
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
    test-the-spelling-is-read-at-thirteen-sites = {
      expr = fx.sites;
      expected = 13;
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
        "ntaChannel"
        "a"
        "a"
        "ntaChannel"
        "a"
        "attrName"
        "attrName"
        "attrName"
        "attrName"
        "a"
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
      };
    };

    # ── THE SITES ──
    test-site-0-hostVals-moves-no-tryEval-witness = site 0 [ ];
    test-site-1-candidate-getHostAt-moves-no-tryEval-witness = site 1 [ ];
    test-site-2-candidate-getNta-is-reached-only-at-the-nta-channel = site 2 [ ];
    test-site-3-candidate-own-get = site 3 [ "candidateChildOwnGet" ];
    test-site-4-child-getHostAt-moves-no-tryEval-witness = site 4 [ ];
    test-site-5-child-getNta-is-reached-only-at-the-nta-channel = site 5 [ ];
    test-site-6-child-own-get = site 6 [
      "childOwnGet"
      "walkOwnGet"
    ];
    test-site-7-getNtaAt-co-located-arm = site 7 [ "getNtaQuotient" ];
    test-site-8-getNtaAt-refusal = site 8 [ "getNtaQuotient" ];
    test-site-9-accessor-get = site 9 [
      "candidateChildOwnGet"
      "childOwnGet"
      "rootGetQuotient"
      "walkOwnGet"
    ];
    test-site-10-accessor-getRepresentative = site 10 [ "rootGetRepresentative" ];
    test-site-11-walk-reader-is-reached-only-at-the-nta-channel = site 11 [ ];
    test-site-12-evalDebug-isQuotientAttr = site 12 [
      "debugGetQuotient"
      "debugGetRepresentative"
    ];
  };
}
