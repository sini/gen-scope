{
  lib,
  genScope,
  genPreludeLib,
  genGraph,
  nixpkgsSrc,
  ...
}:
let
  pkgs = import nixpkgsSrc { system = "x86_64-linux"; };
  ctx = n: t: "${builtins.substring 0 0 (toString (builtins.toFile "mint-err-ctx-${n}" n))}${t}";
  mkFod =
    tag:
    builtins.derivation {
      name = "mint-err-fod";
      system = "x86_64-linux";
      builder = "/bin/sh";
      args = [
        "-c"
        "echo ${tag}"
      ];
      outputHashMode = "flat";
      outputHashAlgo = "sha256";
      outputHash = builtins.hashString "sha256" "mint-err-fixed-payload";
    };
  fod1 = mkFod "a";
  fod2 = mkFod "b";
  fod1Str = fod1 // {
    __toString = _: "plain";
  };
  fod2Str = fod2 // {
    __toString = _: "plain";
  };
  plainDrv = {
    type = "derivation";
    outPath = builtins.unsafeDiscardStringContext fod1.outPath;
  };
  plainDrvStr = plainDrv // {
    __toString = _: "plain";
  };
  fod1ToStrCtx = fod1 // {
    __toString = _: ctx "ts" "plain";
  };
  absorbNonStringRefusal =
    missing:
    "gen-scope.mintStrata: a collapsed node collapses a non-string datum with 1 `==`-equal twin(s) whose store dependencies it does not carry (${builtins.unsafeDiscardStringContext missing}); a collapse keeps its twins' dependency edges, and only a string can carry the union";
  em =
    site: over:
    {
      pass = 0;
      identifier = "n";
      kind = "widget";
      relata = { };
      content = { };
      inherit site;
    }
    // over;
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

    # ── REAL DERIVATIONS & CONTEXT-LOSS REFUSALS ──
    test-real-derivation-different-outpath-refuses-by-name = {
      expr = mintUnderStubIdentity (withKinds [
        (em "site-a" { content.pkg = pkgs.hello; })
        (em "site-b" { content.pkg = pkgs.gnugrep; })
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (conflictingContribution "pkg" "site-a" "site-b");
      };
    };
    test-real-derivation-versus-string-refuses-by-name = {
      expr = mintUnderStubIdentity (withKinds [
        (em "site-a" { content.pkg = pkgs.hello; })
        (em "site-b" { content.pkg = "${pkgs.hello}"; })
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (conflictingContribution "pkg" "site-a" "site-b");
      };
    };
    test-real-derivation-versus-composite-refuses-by-name = {
      expr = mintUnderStubIdentity (withKinds [
        (em "site-a" { content.pkg = pkgs.hello; })
        (em "site-b" {
          content.pkg = {
            pkg = pkgs.hello;
          };
        })
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (conflictingContribution "pkg" "site-a" "site-b");
      };
    };
    test-built-fod-same-outpath-different-context-refuses-by-name = {
      expr = mint (withKinds [
        (em "s1" { content.pkg = fod1; })
        (em "s2" { content.pkg = fod2; })
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (absorbNonStringRefusal fod2.drvPath);
      };
    };
    test-built-fod-plain-kept-before-contextful-twin-refuses-by-name = {
      expr = mint (withKinds [
        (em "s1" { content.pkg = plainDrv; })
        (em "s2" { content.pkg = fod1; })
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (absorbNonStringRefusal fod1.drvPath);
      };
    };
    # Derivations that also carry `__toString`: differing `outPath` contexts must be refused in
    # both orders, and differing `__toString` contexts must be refused too.
    test-derivation-with-toString-different-outpath-context-order-a-refuses-by-name = {
      expr = mint (withKinds [
        (em "s1" { content.pkg = fod1Str; })
        (em "s2" { content.pkg = fod2Str; })
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (absorbNonStringRefusal fod2.drvPath);
      };
    };
    test-derivation-with-toString-different-outpath-context-order-b-refuses-by-name = {
      expr = mint (withKinds [
        (em "s1" { content.pkg = fod2Str; })
        (em "s2" { content.pkg = fod1Str; })
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (absorbNonStringRefusal fod1.drvPath);
      };
    };
    test-derivation-with-toString-plain-before-contextful-refuses-by-name = {
      expr = mint (withKinds [
        (em "s1" { content.pkg = plainDrvStr; })
        (em "s2" { content.pkg = fod1Str; })
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (absorbNonStringRefusal fod1.drvPath);
      };
    };
    test-derivation-with-toString-different-toString-context-refuses-by-name = {
      expr = mint (withKinds [
        (em "s1" { content.pkg = fod1Str; })
        (em "s2" { content.pkg = fod1ToStrCtx; })
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (
          absorbNonStringRefusal (
            builtins.head (builtins.attrNames (builtins.getContext (toString fod1ToStrCtx)))
          )
        );
      };
    };
    # P1: a derivation whose `__toString` drops context before a plain context-bearing twin refuses by name.
    test-derivation-plain-toString-before-bare-twin-refuses-by-name = {
      expr = mint (withKinds [
        (em "s1" {
          content.pkg = fod1 // {
            __toString = _: "plain";
          };
        })
        (em "s2" { content.pkg = fod1; })
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (absorbNonStringRefusal fod1.drvPath);
      };
    };
    # Equal site text in the same pass falls back to arrival order: contextless before contextful refuses.
    test-same-site-text-arrival-order-contextless-first-refuses-by-name = {
      expr = mint (withKinds [
        (em "same" { content.pkg = plainDrv; })
        (em "same" { content.pkg = fod1; })
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (absorbNonStringRefusal fod1.drvPath);
      };
    };
    # Bounded 3-level walk on colliding composites: nested derivation context loss refuses by name.
    test-nested-derivation-beside-hello-order-a-refuses-by-name = {
      expr = mint (withKinds [
        (em "s1" {
          content = {
            big = pkgs.hello;
            p.q = fod1;
          };
        })
        (em "s2" { content.p.q = fod2; })
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (absorbNonStringRefusal fod2.drvPath);
      };
    };
    test-nested-derivation-beside-hello-order-b-refuses-by-name = {
      expr = mint (withKinds [
        (em "s1" {
          content = {
            big = pkgs.hello;
            p.q = fod2;
          };
        })
        (em "s2" { content.p.q = fod1; })
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (absorbNonStringRefusal fod1.drvPath);
      };
    };
    test-nested-derivation-without-hello-refuses-by-name = {
      expr = mint (withKinds [
        (em "s1" { content.p.q = fod1; })
        (em "s2" { content.p.q = fod2; })
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (absorbNonStringRefusal fod2.drvPath);
      };
    };
    test-nested-derivation-in-list-refuses-by-name = {
      expr = mint (withKinds [
        (em "s1" { content.p = [ fod1 ]; })
        (em "s2" { content.p = [ fod2 ]; })
      ]);
      expectedError = {
        type = "ThrownError";
        msg = exactly (absorbNonStringRefusal fod2.drvPath);
      };
    };

    # ── CALLER-VISIBLE LAZINESS DEMAND CONTROL & COLLIDING COMPOSITE THROW ──
    test-unread-content-throw-fires-when-demanded = {
      expr =
        (mint (withKinds [ (em "s1" { content.bad = throw "unread-scalar"; }) ])).nodes.n.content.bad;
      expectedError = {
        type = "ThrownError";
        msg = "^unread-scalar$";
      };
    };
    test-colliding-composite-throw-refuses-at-call-time = {
      expr =
        (mint (withKinds [
          (em "s1" {
            content.r = {
              bad = throw "colliding-boom";
            };
          })
          (em "s2" {
            content.r = {
              bad = throw "colliding-boom";
            };
          })
        ])).strata;
      expectedError = {
        type = "ThrownError";
        msg = "^colliding-boom$";
      };
    };

    # ── EVERY REFUSAL OF `mintStrata` FIRES AT CALL TIME (`.strata`-ONLY READER, INCL. STRATUM 1) ──
    test-strata-only-unresolved-relatum-stratum-0-fires-at-call-time = {
      expr =
        (mint (withKinds [
          (em "s0" {
            pass = 0;
            identifier = "app";
            relata.backing = "missing";
          })
        ])).strata;
      expectedError = {
        type = "ThrownError";
        msg = exactly (unresolvedRelatum "missing" "backing" "widget" 0);
      };
    };
    test-strata-only-unresolved-relatum-stratum-1-fires-at-call-time = {
      expr =
        (mint (withKinds [
          (em "s0" {
            pass = 0;
            identifier = "ok";
          })
          (em "s1" {
            pass = 1;
            identifier = "app";
            relata.backing = "missing";
          })
        ])).strata;
      expectedError = {
        type = "ThrownError";
        msg = exactly (unresolvedRelatum "missing" "backing" "widget" 1);
      };
    };
    test-strata-only-same-pass-conflict-on-unread-node-fires-at-call-time = {
      expr =
        (mintUnderStubIdentity (withKinds [
          (em "s0" {
            identifier = "clean";
            content.v = 1;
          })
          conflictOtherA
          conflictOtherB
        ])).strata;
      expectedError = {
        type = "ThrownError";
        msg = exactly (conflictingContribution "host" "site-x" "site-y");
      };
    };
    test-strata-only-cross-pass-stratum-1-conflict-fires-at-call-time = {
      expr =
        (mintUnderStubIdentity (withKinds [
          (em "s0" {
            pass = 0;
            identifier = "clean";
            content.v = 1;
          })
          (em "site-a" {
            pass = 0;
            identifier = "n";
            content.port = 80;
          })
          (em "site-b" {
            pass = 1;
            identifier = "n";
            content.port = 443;
          })
        ])).strata;
      expectedError = {
        type = "ThrownError";
        msg = exactly (conflictingContribution "port" "site-a" "site-b");
      };
    };
    test-strata-only-unknown-emitter-field-fires-at-call-time = {
      expr = (mint (withKinds [ smuggledFieldEmitter ])).strata;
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
    test-strata-only-fod-context-loss-on-unread-node-fires-at-call-time = {
      expr =
        (mint (withKinds [
          (em "s0" {
            identifier = "clean";
            content.v = 1;
          })
          (em "s1" {
            identifier = "b";
            content.pkg = fod1;
          })
          (em "s2" {
            identifier = "b";
            content.pkg = fod2;
          })
        ])).strata;
      expectedError = {
        type = "ThrownError";
        msg = exactly (absorbNonStringRefusal fod2.drvPath);
      };
    };
    test-strata-only-stratum-1-fod-context-loss-fires-at-call-time = {
      expr =
        (mint (withKinds [
          (em "s0" {
            pass = 0;
            identifier = "b";
            content.pkg = fod1;
          })
          (em "s1" {
            pass = 1;
            identifier = "b";
            content.pkg = fod2;
          })
        ])).strata;
      expectedError = {
        type = "ThrownError";
        msg = exactly (absorbNonStringRefusal fod2.drvPath);
      };
    };
  };
}
