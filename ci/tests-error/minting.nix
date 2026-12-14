{
  lib,
  genScope,
  genPreludeLib,
  genGraph,
  ...
}:
let
  H = import ./_helpers.nix { inherit genScope genPreludeLib; };
  inherit (H)
    exactly
    refusals
    ;

  # ── THE MINTING FIXTURES ──
  # Shared with `tests/mint.nix`, which holds the same run's non-refusal cells. The two refusal
  # TEXTS are defined there and read here, so the specification of those bytes has one copy.
  mintFixtures = import ../tests/_fixtures/mint.nix {
    inherit
      lib
      genScope
      genPreludeLib
      genGraph
      ;
  };
  inherit (mintFixtures)
    mint
    mintUnderStubIdentity
    mkEmitter
    withKinds
    db
    conflictA
    conflictB
    conflictOtherA
    conflictOtherB
    crossPassConflictA
    crossPassConflictB
    smuggledFieldEmitter
    unresolvedRelatum
    conflictingContribution
    ;
in
{
  # ── THE MINTING ENTRY'S REFUSALS ──
  # The same staged run whose non-refusal cells are `flake.tests.minting` in `tests/mint.nix`. They
  # are split by the shape of the assertion and not by subject: these name a MESSAGE, and a cell
  # with a throwing `expr` crashes the batch asserter behind `checks.default` rather than failing.
  config.flake.testsError.minting-refusals = {
    # ── ONE REFUSAL, THREE REACHABLE CAUSES, EACH BY ITS OWN TEXT ──
    # The three differ only in why the lookup misses, which is why they land on one mechanism; each
    # message names the relatum, the label, the kind being minted and the emitting pass, so the three
    # texts are distinct and no cell can pass on another's construction.
    #
    # A same-pass relatum: the node is not in the frozen set, because the set is accumulated from
    # STRICTLY EARLIER strata only. Merging two adjacent strata turns an earlier-pass relatum into a
    # same-pass one and turns success into refusal with no conflicting contribution anywhere — which
    # is meaning being stratification-dependent by construction (ADR-0016 ruling 7).
    test-a-same-pass-relatum-refuses-by-name = {
      expr = mint (withKinds [
        (mkEmitter {
          pass = 0;
          identifier = "db";
          kind = "store";
        })
        (mkEmitter {
          pass = 0;
          identifier = "app";
          kind = "service";
          relata.backing = "db";
        })
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (unresolvedRelatum "db" "backing" "service" 0);
      };
    };
    # The root as a relatum: the root has an identifier by declaration and NO identity (ADR-0016
    # ruling 5). Resolution is identifier-to-identity, so there is nothing for it to resolve to.
    test-the-root-as-a-relatum-refuses-by-name = {
      expr = mint (withKinds [
        db
        (mkEmitter {
          pass = 1;
          identifier = "app";
          kind = "service";
          relata.scope = "root";
        })
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (unresolvedRelatum "root" "scope" "service" 1);
      };
    };
    # A nonexistent identifier: no entry.
    test-a-nonexistent-identifier-refuses-by-name = {
      expr = mint (withKinds [
        db
        (mkEmitter {
          pass = 1;
          identifier = "app";
          kind = "service";
          relata.backing = "nosuchnode";
        })
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (unresolvedRelatum "nosuchnode" "backing" "service" 1);
      };
    };

    # ── WITHIN ONE PASS, CONFLICTING CONTRIBUTIONS REFUSE BY NAME ──
    # Refusal at content merge, exactly as nixpkgs refuses two conflicting definitions of one option.
    # It names the identity, the conflicting key and both emitters' sites, and it reads through a
    # substituted authority so the identity in the message is a text a cell can anchor.
    test-conflicting-same-pass-contributions-refuse-by-name = {
      expr = mintUnderStubIdentity (withKinds [
        conflictOtherA
        conflictOtherB
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (conflictingContribution "host" "site-x" "site-y");
      };
    };

    # ── CROSS-PASS, A SETTLED KEY DISAGREEING REFUSES BY NAME ──
    # Same merge-time mechanism as the cell above; only the two emitters' passes differ (0 and 2
    # rather than both 1), which is what makes the replacement cross-pass rather than same-pass.
    # `tests/mint.nix`'s cross-pass comment marks this RULED and reads the merge arm this refuses.
    test-a-cross-pass-settled-key-disagreement-refuses-by-name = {
      expr = mintUnderStubIdentity (withKinds [
        crossPassConflictA
        crossPassConflictB
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (conflictingContribution "port" "site-cpc-a" "site-cpc-b");
      };
    };

    # ── PERMUTATION, ARM 1b: THE REFUSAL SET MOVES WITH ORDER OR IT DOES NOT ──
    # A permutation cell that compares only successful output passes on a construction whose REFUSAL
    # set moves with order. These two anchor the same literal on the two orders, so a refusal that
    # named its sites in emitter order would fail one of them.
    test-arm-1b-refusal-is-identical-under-within-pass-order-a = {
      expr = mintUnderStubIdentity (withKinds [
        conflictA
        conflictB
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (conflictingContribution "port" "site-a" "site-b");
      };
    };
    test-arm-1b-refusal-is-identical-under-within-pass-order-b = {
      expr = mintUnderStubIdentity (withKinds [
        conflictB
        conflictA
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (conflictingContribution "port" "site-a" "site-b");
      };
    };

    # ── AN UNKNOWN EMITTER FIELD REFUSES BY NAME ──
    # `smuggledFieldEmitter` is `wellFormedEmitter` (asserted admitted, `tests/mint.nix`'s green
    # twin) plus one field neither `mintOne` nor anything upstream of it reads — standing for a
    # kind-option contribution smuggled onto an emitter record, which is what the measured defect
    # let through silently. The emitter is checked at intake by the shared checks, closed on purpose
    # beyond R5's open record, so the refusal is a `throw` naming the door, the
    # field and the accepted set — catchable, where `mintOne`'s closed pattern aborted past `tryEval`.
    test-an-unknown-emitter-field-refuses-by-name = {
      expr = mint (withKinds [ smuggledFieldEmitter ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (
          refusals.unknownOption "gen-scope.mintStrata: an emitter" [
            "pass"
            "identifier"
            "kind"
            "relata"
            "content"
            "site"
          ] "kindOption"
        );
      };
    };
  };
}
