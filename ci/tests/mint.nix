# THE MINTING ENTRY'S ORACLE — the staged run's frozen-set semantics, asserted on the entry the
# library publishes.
#
# These cells assert that an identifier is the scope graph's vertex name and not the identity
# (ADR-0016 ruling 5), that a pass resolves relata only against identities settled by STRICTLY
# EARLIER passes, and that a cycle is inexpressible because it would require a pass to see its own
# output (ADR-0016 ruling 7).
#
# ★ THEY ARE WRITTEN AGAINST A SPECIFIED SURFACE AND AGAINST NO IMPLEMENTATION, which is what lets
# the implementation be derived against them rather than the other way round — and it is only worth
# anything if the cells that pass are, to the byte, the cells that were written before the subject
# existed. A suite whose assertions are adjusted to what the code turned out to do reports a
# property it no longer tests.
#
# ★★ THE CELLS WHOSE SUBJECT IS A REFUSAL MESSAGE ARE NOT HERE. `tryEval` returns
# `{ success, value }` and discards the text, so a suite of booleans is equally satisfied by a
# construction with one refusal in it; `expectedError` is the assertion for that, and a cell with a
# throwing `expr` crashes `checks.default`'s batch asserter rather than failing. They live in
# `ci/tests-error.nix` as the `minting-refusals` suite, on the fixtures this file also reads.
#
# The handles, the substituted drivers, the emitter fixtures and the two refusal texts are in
# `_fixtures/mint.nix`, shared with that suite so the refusal texts have one definition.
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
  mkFod =
    tag:
    builtins.derivation {
      name = "mint-fod";
      system = "x86_64-linux";
      builder = "/bin/sh";
      args = [
        "-c"
        "echo ${tag}"
      ];
      outputHashMode = "flat";
      outputHashAlgo = "sha256";
      outputHash = builtins.hashString "sha256" "mint-fixed-payload";
    };
  fod1 = mkFod "a";
  fod1Str = fod1 // {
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
  sharedCycle =
    let
      s = {
        a = s;
      };
    in
    s;
  mkDag =
    n:
    if n == 0 then
      "leaf"
    else
      let
        c = mkDag (n - 1);
      in
      {
        a = c;
        b = c;
      };
  dag24 = mkDag 24;
  fixtures = import ./_fixtures/mint.nix {
    inherit
      lib
      genScope
      genPreludeLib
      genGraph
      ;
  };
  inherit (fixtures)
    mint
    mintModule
    mintShortSchedule
    scheduleSpy
    emittedSpy
    settledSpy
    advanceFormalsSpy
    withKinds
    fixtureSchedule
    fixtureUnrelated
    fixtureSparse
    fixtureAdmitted
    fixtureSwapped
    fixtureCrossPass
    fixtureCrossPassAgreeing
    db
    web
    app
    collapseA
    collapseB
    wellFormedEmitter
    unresolvedRelatum
    conflictingContribution
    ;

  # The message, pinned to the byte. `escapeRegex` is the prelude's own, and it escapes every
  # metacharacter that occurs in the refusal literals — measured over them, the live set is `.`, `(`
  # and `)`. The prelude's escape set and nixpkgs' are NOT identical: they disagree on `]`, which
  # the prelude escapes and nixpkgs leaves bare. No literal there contains one, so the disagreement
  # cannot reach these patterns; a literal that grows one should be re-measured rather than assumed.
  exactly = msg: "^" + genPreludeLib.escapeRegex msg + "$";

  # The quotient cells' instruments: a text carrying one store path, and the count of the paths a
  # string carries. `==` cannot see a lost context, so every such cell counts.
  ctx = n: t: "${builtins.substring 0 0 (toString (builtins.toFile "mint-ctx-${n}" n))}${t}";
  ca = ctx "a" "x";
  cb = ctx "b" "x";
  ctxN = s: builtins.length (builtins.attrNames (builtins.getContext s));
  didThrow = e: !(builtins.tryEval (builtins.deepSeq e null)).success;
  # An emitter of node `n` at pass 1, of kind `service`, sited `site`, unless overridden.
  em =
    site: over:
    {
      pass = 1;
      identifier = "n";
      kind = "service";
      relata = { };
      content = { };
      inherit site;
    }
    // over;
  dbNode = em "s-db" {
    pass = 0;
    identifier = "db";
    kind = "store";
  };
in
{
  flake.tests.minting = {
    # ── THE INSTRUMENT CONTROLS ──
    # The library-reachability cell says the suite is evaluating something rather than agreeing with
    # itself; the two formals cells say `functionArgs` can SEE a field, without which every absence
    # asserted below is one a blind instrument would report identically.
    test-control-the-library-is-reachable-and-a-shipped-entry-is-live = {
      expr = {
        mkClaim = builtins.isFunction genScope.mkClaim;
        resolveClaims = lib.isFunction genScope.resolveClaims; # a door: a functor, which `builtins.isFunction` does not read
      };
      expected = {
        mkClaim = true;
        resolveClaims = true;
      };
    };
    test-control-an-extra-formal-is-visible-to-the-formals-instrument = {
      expr = builtins.attrNames (
        builtins.functionArgs (
          {
            emitters,
            kinds,
            frozen,
          }:
          null
        )
      );
      expected = [
        "emitters"
        "frozen"
        "kinds"
      ];
    };
    test-control-an-extra-per-stratum-field-is-visible-to-the-formals-instrument = {
      expr = builtins.attrNames (
        builtins.functionArgs (
          {
            stratum,
            items,
            frozen,
          }:
          null
        )
      );
      expected = [
        "frozen"
        "items"
        "stratum"
      ];
    };

    # ── THE TWO REFUSALS ARE DISCRIMINATED ──
    # Asserted against EACH OTHER rather than merely both non-empty. Both patterns are anchored at
    # both ends, so `match`'s whole-match and the runner's search agree on them; a pattern that
    # matched the other message would make the refusal cells interchangeable.
    test-the-two-refusal-patterns-do-not-match-each-others-message = {
      expr =
        let
          unresolved = unresolvedRelatum "db" "backing" "service" 0;
          conflict = conflictingContribution "port" "site-a" "site-b";
        in
        {
          unresolvedPatternOnConflict = builtins.match (exactly unresolved) conflict != null;
          conflictPatternOnUnresolved = builtins.match (exactly conflict) unresolved != null;
          eachPatternMatchesItsOwn =
            builtins.match (exactly unresolved) unresolved != null
            && builtins.match (exactly conflict) conflict != null;
        };
      expected = {
        unresolvedPatternOnConflict = false;
        conflictPatternOnUnresolved = false;
        eachPatternMatchesItsOwn = true;
      };
    };

    # ── THE ENTRY'S OPERANDS ──
    # The entry is positional (R7): `mintStrata kinds emitters`, the kind
    # registry first and the emitters — what is minted — last. Its arity is the structure: one
    # operand is an entry waiting for the emitters, and two answer the result record.
    test-entry-takes-kinds-then-emitters = {
      expr = {
        waitsForEmitters = builtins.isFunction (genScope.mintStrata fixtureAdmitted.kinds);
        answers = builtins.isAttrs (genScope.mintStrata fixtureAdmitted.kinds fixtureAdmitted.emitters);
      };
      expected = {
        waitsForEmitters = true;
        answers = true;
      };
    };
    # The authority is injected by the library and never supplied by a caller: a caller-supplied
    # minter makes one minting authority a convention rather than a fact (ADR-0016 ruling 5). A
    # caller-supplied frozen set is refused on the neighbouring ground — a forgeable frozen set is a
    # rule authors must obey rather than a construction — and a stratum-0 seed would be that set
    # under another name. The entry's two operands are the whole of what a caller supplies, so a
    # value carried beside them in the fixture record never reaches the mint: a throwing value in
    # each place leaves the result unchanged.
    test-entry-formals-admit-neither-the-authority-nor-a-frozen-set = {
      expr =
        mint (
          fixtureAdmitted
          // {
            hashIdentity = throw "hashIdentity was read";
            frozen = throw "frozen was read";
            frozenSet = throw "frozenSet was read";
            seed = throw "seed was read";
          }
        ) == mint fixtureAdmitted;
      expected = true;
    };
    # The control on the same construction: a throwing value in a DECLARED field is read.
    test-entry-formals-answer-present-for-the-two-declared-fields = {
      expr =
        map (f: (builtins.tryEval (mint (fixtureAdmitted // { ${f} = throw "${f} was read"; }))).success)
          [
            "emitters"
            "kinds"
          ];
      expected = [
        false
        false
      ];
    };
    test-module-formals-carry-the-authority-and-the-driver = {
      expr = builtins.attrNames (builtins.functionArgs mintModule);
      expected = [
        "graph"
        "hashIdentity"
        "prelude"
        "stratify"
      ];
    };

    # ── THE RESULT RECORD, AND THE KIND STRATUM'S ABSENCE FROM IT ──
    # The remedy for a late kind-option contribution is a SHAPE, so its oracle is structural: the
    # entry does not participate in the fixpoint that produces kind options, and the observable form
    # of that is a result carrying no handle through which one could be re-opened. Asserting a throw
    # instead would be vacuous — under this construction there is nothing to throw.
    # `sites` joins as a fifth top-level field, a sibling of `nodes` rather than a
    # fourth field forced into it (`AGENTS.md:216`'s argument-set closure names `{ emitters, kinds
    # }`, not the return record — this cell's own name and `expected` list are updated to the new
    # closed set, five rather than four).
    test-result-record-is-exactly-nodes-edges-sites-strata-and-unrun = {
      expr = builtins.attrNames (mint fixtureAdmitted);
      expected = [
        "edges"
        "nodes"
        "sites"
        "strata"
        "unrun"
      ];
    };
    test-kind-stratum-is-an-argument-with-no-handle-in-the-result = {
      expr = {
        isAnArgument =
          !(builtins.tryEval (mint (fixtureAdmitted // { kinds = throw "kinds was read"; }))).success;
        reopenableFromTheResult = mint fixtureAdmitted ? kinds;
      };
      expected = {
        isAnArgument = true;
        reopenableFromTheResult = false;
      };
    };

    # ── THE SCHEDULE IS THE DECLARED INDICES, ASCENDING, DEDUPLICATED ──
    # Not a range and not a topological sort. Ascending because pass N's predecessors are passes
    # 0..N-1. Deriving it from the declared set is what removes the cost of the empty strata a range
    # would run, without introducing a limit anywhere.
    test-schedule-is-the-distinct-declared-passes-ascending = {
      expr = (scheduleSpy fixtureSchedule).unrun;
      expected = [
        0
        3
        7
      ];
    };
    test-strata-is-the-schedule-length = {
      expr = (mint fixtureSchedule).strata;
      expected = 3;
    };
    test-a-sparse-declaration-does-not-become-a-contiguous-range = {
      expr = (scheduleSpy fixtureSparse).unrun;
      expected = [
        0
        7
      ];
    };
    test-a-sparse-declaration-runs-two-strata-not-eight = {
      expr = (mint fixtureSparse).strata;
      expected = 2;
    };

    # ── THE SCHEDULE IS IMMUTABLE BECAUSE NOTHING IS EMITTED INTO IT ──
    # A stratum does not produce emitters. What varies per stratum is what each emitter mints; which
    # emitters exist is fixed before the first stratum runs. If a stratum could emit an emitter
    # carrying a fresh declared pass, the schedule computed at the start would be incomplete and the
    # boundedness of the run would be delivering silence rather than a theorem.
    test-advance-emits-nothing-at-every-stratum = {
      expr = (emittedSpy fixtureUnrelated).unrun;
      expected = [
        [ ]
        [ ]
        [ ]
      ];
    };
    # Without this the cell above passes on an `advance` that returns nothing at all.
    test-control-settled-is-non-empty-at-the-same-strata = {
      expr = (settledSpy fixtureUnrelated).unrun;
      expected = [
        true
        true
        true
      ];
    };

    # ── NO VIEW OF IN-FLIGHT STATE ──
    # The per-stratum record is the driver's and gains no third field here. A user-visible "is X
    # minted yet?" during a pass would make the answer depend on evaluation order inside the pass,
    # which is what the unordered within-pass fold is constructed to avoid.
    test-advance-record-is-exactly-stratum-and-items = {
      expr = (advanceFormalsSpy fixtureSchedule).unrun;
      expected = [
        "items"
        "stratum"
      ];
    };

    # ── EMPTINESS OF THE LEFTOVER SET IS A THEOREM, NOT AN OBSERVATION ──
    # The schedule is DERIVED FROM the declared passes, so no emitter's pass can fall outside it.
    test-nothing-is-left-unrun-on-any-fixture = {
      expr = map (f: (mint f).unrun) [
        fixtureAdmitted
        fixtureSchedule
        fixtureCrossPass
      ];
      expected = [
        [ ]
        [ ]
        [ ]
      ];
    };
    # The arming, and without it the cell above is satisfied by a run that drops items silently: a
    # driver whose schedule omits one declared stratum must REPORT the leftovers and must not throw.
    test-armed-a-schedule-omitting-driver-reports-leftovers-without-throwing = {
      expr =
        let
          attempt = builtins.tryEval (
            let
              u = (mintShortSchedule fixtureSchedule).unrun;
            in
            builtins.deepSeq u u
          );
        in
        {
          inherit (attempt) success;
          leftoversReported = attempt.success && builtins.length attempt.value > 0;
        };
      expected = {
        success = true;
        leftoversReported = true;
      };
    };

    # ── THE ADMITTED CASE, AND LABELLED INCIDENCE ──
    # One node plus one edge per relatum, each edge carrying the relation's label for that relatum —
    # the same label that keyed the identity. The label set is one vocabulary shared between
    # identity and traversal, which is what makes choosing a label choosing a traversal token
    # (ADR-0024 as amended).
    test-a-resolving-relatum-is-admitted = {
      expr = builtins.attrNames (mint fixtureAdmitted).nodes;
      expected = [
        "app"
        "db"
        "web"
      ];
    };
    test-one-node-and-one-labelled-edge-per-relatum = {
      expr =
        let
          r = mint fixtureAdmitted;
          sorted = builtins.sort (a: b: a < b);
        in
        {
          nodes = builtins.length (builtins.attrNames r.nodes);
          edges = builtins.length r.edges;
          labels = sorted (map (e: e.label) r.edges);
          froms = sorted (genPreludeLib.unique (map (e: e.from) r.edges));
          tos = sorted (map (e: e.to) r.edges);
        };
      expected = {
        nodes = 3;
        edges = 2;
        labels = [
          "backing"
          "fronting"
        ];
        froms = [ "app" ];
        tos = [
          "db"
          "web"
        ];
      };
    };
    # The label set is a SET: a permuted expectation must still pass, so the cell above is not
    # secretly asserting an emission order.
    test-the-label-set-survives-a-permuted-expectation = {
      expr =
        let
          declared = [
            "fronting"
            "backing"
          ];
          found = map (e: e.label) (mint fixtureAdmitted).edges;
          sorted = builtins.sort (a: b: a < b);
        in
        sorted found == sorted declared;
      expected = true;
    };
    # And a CHANGED label set must not: without this the set comparison above is satisfied by any
    # two-element result.
    test-a-changed-label-set-is-visible-to-the-same-comparison = {
      expr =
        let
          changed = [
            "backing"
            "adjacent"
          ];
          found = map (e: e.label) (mint fixtureAdmitted).edges;
          sorted = builtins.sort (a: b: a < b);
        in
        sorted found == sorted changed;
      expected = false;
    };

    # ── CROSS-PASS CONTRIBUTION ──
    # A later pass naming an identity already in the frozen set contributes content: the freeze is
    # over MEMBERSHIP, so the map's values may be revisited, and two emitters never yield two nodes.
    # It never re-mints, and on this fixture — whose two emissions carry DIFFERENT keys — it does
    # not refuse.
    #
    # ★ WHAT IS FORECLOSED IS REFUSAL AT MINTING, AND ONLY THAT. Two emitters never yield two nodes
    # and minting never fails on this input (ADR-0016), which is what the cell below reads. Refusal
    # at content MERGE is NOT foreclosed, and the case where a later pass DISAGREES on a key an
    # earlier pass already settled is RULED: replacement is refused by
    # name, through the same message the same-pass disagreement branch already writes, on the
    # ground that the staged standard model only grows and a replacement is a retraction. Adding a
    # key or agreeing on one is revision rather than replacement and merges, which is what the cell
    # below and `test-a-later-pass-agreeing-and-adding-merges-onto-one-node` further down each read
    # a different instance of. The refuse arm cannot sit in this suite — a throwing `expr` crashes
    # the batch asserter — and lives in `minting-refusals` as
    # `test-a-cross-pass-settled-key-disagreement-refuses-by-name`.
    test-a-later-pass-contributes-content-without-a-second-node = {
      expr =
        let
          r = mint fixtureCrossPass;
        in
        {
          nodes = builtins.attrNames r.nodes;
          content = r.nodes.svc.content;
        };
      expected = {
        nodes = [ "svc" ];
        content = {
          host = "h";
          port = 80;
        };
      };
    };
    # A second instance of the same merge arm: a key the later pass REPEATS with the SAME value the
    # earlier pass already settled (agreement), beside a key only the later pass declares
    # (addition). Neither is the refused replacement, so both merge onto the one node
    # `csvc` already names — the positive control paired with the refuse cell in
    # `minting-refusals`.
    test-a-later-pass-agreeing-and-adding-merges-onto-one-node = {
      expr =
        let
          r = mint fixtureCrossPassAgreeing;
        in
        {
          nodes = builtins.attrNames r.nodes;
          content = r.nodes.csvc.content;
        };
      expected = {
        nodes = [ "csvc" ];
        content = {
          shared = "x";
          extra = "y";
        };
      };
    };

    # ── WITHIN ONE PASS, IDENTICAL CONTRIBUTIONS COLLAPSE ──
    test-same-pass-identical-contributions-collapse = {
      expr =
        let
          r = mint (withKinds [
            collapseA
            collapseB
          ]);
        in
        {
          nodes = builtins.attrNames r.nodes;
          content = r.nodes.dup.content;
        };
      expected = {
        nodes = [ "dup" ];
        content.port = 80;
      };
    };

    # ── SITES: A COLLAPSED DIAMOND'S PROVENANCE IS RECOVERABLE ──
    # `mergeGroup`'s success branch computes `sites` from the settled group's own `records` rather
    # than from `contributed.sites`: that per-key accumulator writes a key's site only on the fold
    # branch that first sees the key, so a second agreeing producer's site is unrecoverable from it
    # even read as-is. This is the diamond that dropped one producer before the repair.
    test-sites-both-producers-recoverable-on-a-collapsed-diamond = {
      expr =
        (mint (withKinds [
          collapseA
          collapseB
        ])).sites.dup;
      expected = [
        "site-a"
        "site-b"
      ];
    };

    # `sites` rides the same within-pass total order `itemsAt` already imposes rather than
    # presentation order, so it does not reopen the invariant
    # `test-arm-1b-within-pass-order-is-byte-identical` already asserts over the whole result — this
    # cell restates it narrowed to the new field alone.
    test-sites-order-is-presentation-invariant = {
      expr =
        builtins.toJSON
          (mint (withKinds [
            collapseA
            collapseB
          ])).sites == builtins.toJSON
          (mint (withKinds [
            collapseB
            collapseA
          ])).sites;
      expected = true;
    };

    # A singleton contributor is not a special case: `sites.<id>` is still a list, one element,
    # never a bare string or an omitted key. Catches an implementation that only handles the
    # multi-producer branch.
    test-sites-singleton-producer-is-a-one-element-list = {
      expr = (mint fixtureAdmitted).sites;
      expected = {
        db = [ "site-db" ];
        web = [ "site-web" ];
        app = [ "site-app" ];
      };
    };

    # ── PERMUTATION, ARM 1a: EMITTER PRESENTATION ORDER ──
    # Pass assignment is declared by the emitter and the contribution order IS pass order, so the
    # schedule is invariant under presentation order and so is everything downstream of it. Compared
    # through `toJSON` because that is byte identity rather than structural equality, and because a
    # result carrying a function would fail the comparison instead of silently satisfying it.
    test-arm-1a-emitter-presentation-order-is-byte-identical = {
      expr =
        builtins.toJSON (mint fixtureAdmitted) == builtins.toJSON (
          mint (withKinds [
            app
            web
            db
          ])
        );
      expected = true;
    };
    # The arming: exchanging the two relatum VALUES between the two labels leaves the label set and
    # the emitter list identical and must still produce a different result.
    test-control-arm-1a-swapped-relatum-values-differ = {
      expr = builtins.toJSON (mint fixtureAdmitted) == builtins.toJSON (mint fixtureSwapped);
      expected = false;
    };

    # ── PERMUTATION, ARM 1b: ORDER WITHIN ONE PASS ──
    test-arm-1b-within-pass-order-is-byte-identical = {
      expr =
        builtins.toJSON (
          mint (withKinds [
            collapseA
            collapseB
          ])
        ) == builtins.toJSON (
          mint (withKinds [
            collapseB
            collapseA
          ])
        );
      expected = true;
    };

    # ── GREEN TWIN: THE SIX KNOWN FIELDS ARE STILL ADMITTED ──
    # `wellFormedEmitter` carries exactly the fields an emitter has and nothing else; the refusal in
    # `ci/tests-error.nix`'s `minting-refusals` suite is the same record plus one field this cell
    # proves is not what's making it mint.
    test-green-twin-well-formed-emitter-mints = {
      expr =
        let
          r = mint (withKinds [ wellFormedEmitter ]);
        in
        {
          nodes = builtins.attrNames r.nodes;
          content = r.nodes.carrier.content;
        };
      expected = {
        nodes = [ "carrier" ];
        content.tag = "well-formed";
      };
    };

    # ── A COLLAPSE IS A QUOTIENT (ADR-0034) ──
    # Agreeing contributions are compared by `==`, which does not see string context, so each cell
    # counts the store paths the kept string carries. Every kept STRING carries every emitter's:
    # content values, the identifier, the kind and each relatum.
    test-collapsed-content-carries-every-emitters-contexts = {
      expr = map (r: ctxN r.nodes.n.content.k) [
        (mint (withKinds [
          (em "a" { content.k = "x"; })
          (em "b" { content.k = ca; })
        ]))
        (mint (withKinds [
          (em "a" { content.k = ca; })
          (em "b" { content.k = "x"; })
        ]))
        # Across passes, with a third emitter that lacks the key.
        (mint (withKinds [
          (em "a" {
            pass = 0;
            content.k = ca;
          })
          (em "b" {
            pass = 2;
            content.k = cb;
          })
          (em "c" {
            pass = 3;
            content.o = 1;
          })
        ]))
      ];
      expected = [
        1
        1
        2
      ];
    };
    test-collapsed-identifier-and-relatum-carry-every-emitters-contexts = {
      expr =
        let
          r = mint (withKinds [
            dbNode
            (em "a" {
              identifier = ctx "ia" "app";
              relata.backing = ctx "ra" "db";
            })
            (em "b" {
              identifier = ctx "ib" "app";
              relata.backing = ctx "rb" "db";
            })
          ]);
        in
        {
          edges = builtins.length r.edges;
          from = ctxN (builtins.head r.edges).from;
          to = ctxN (builtins.head r.edges).to;
        };
      expected = {
        edges = 1;
        from = 2;
        to = 2;
      };
    };
    # The third of three emitters alone carries a context: it is kept everywhere.
    test-a-third-emitters-context-is-kept = {
      expr =
        let
          r = mint (withKinds [
            dbNode
            (em "a" {
              identifier = "app";
              relata.backing = "db";
              content.k = "x";
            })
            (em "b" {
              identifier = "app";
              relata.backing = "db";
              content.k = "x";
            })
            (em "c" {
              identifier = ctx "i3" "app";
              relata.backing = ctx "r3" "db";
              content.k = ctx "k3" "x";
            })
          ]);
        in
        {
          content = ctxN r.nodes.app.content.k;
          from = ctxN (builtins.head r.edges).from;
          to = ctxN (builtins.head r.edges).to;
        };
      expected = {
        content = 1;
        from = 1;
        to = 1;
      };
    };
    test-collapsed-kind-carries-every-emitters-contexts = {
      expr =
        ctxN
          (mint (withKinds [
            (em "a" { kind = ctx "ka" "service"; })
            (em "b" { kind = ctx "kb" "service"; })
          ])).nodes.n.kind;
      expected = 2;
    };
    # The identity drops context, so twins carrying contexts mint the plain node's identity.
    test-twins-with-contexts-mint-the-plain-identity = {
      expr =
        (mint (withKinds [
          (em "a" {
            identifier = ctx "ia" "n";
            kind = ctx "ka" "service";
            content.k = ca;
          })
          (em "b" {
            identifier = ctx "ib" "n";
            kind = ctx "kb" "service";
            content.k = cb;
          })
        ])).nodes.n.identity == (mint (withKinds [ (em "a" { }) ])).nodes.n.identity;
      expected = true;
    };
    # Controls: what the collapse does not touch reads as before.
    test-collapse-leaves-sites-strata-conflicts-and-single-emitters-as-they-were = {
      expr =
        let
          twins = mint (withKinds [
            (em "a" { content.k = ca; })
            (em "b" { content.k = cb; })
          ]);
          single = mint (withKinds [ (em "a" { content.k = ca; }) ]);
        in
        {
          sites = twins.sites.n;
          strata = twins.strata;
          list =
            (mint (withKinds [
              (em "a" { content.l = [ "x" ]; })
              (em "b" { content.l = [ "x" ]; })
            ])).nodes.n.content;
          conflict = didThrow (
            mint (withKinds [
              (em "a" { content.k = "x"; })
              (em "b" { content.k = "y"; })
            ])
          );
          single = {
            ctx = ctxN single.nodes.n.content.k;
            inherit (single.nodes.n) kind;
            sites = single.sites.n;
          };
        };
      expected = {
        sites = [
          "a"
          "b"
        ];
        strata = 1;
        list.l = [ "x" ];
        conflict = true;
        single = {
          ctx = 1;
          kind = "service";
          sites = [ "a" ];
        };
      };
    };
    # Control: keys only one emitter writes are kept, unchanged, beside a collapsed one.
    test-collapse-keeps-every-unshared-key-unchanged = {
      expr =
        let
          r = mint (withKinds [
            (em "a" {
              content = {
                k = "x";
                p = 1;
              };
            })
            (em "b" {
              content = {
                k = "x";
                q = ca;
              };
            })
          ]);
        in
        {
          keys = builtins.attrNames r.nodes.n.content;
          p = r.nodes.n.content.p;
          q = [
            r.nodes.n.content.q
            (ctxN r.nodes.n.content.q)
          ];
        };
      expected = {
        keys = [
          "k"
          "p"
          "q"
        ];
        p = 1;
        q = [
          "x"
          1
        ];
      };
    };
    # ★ THE OPEN DEFECT, PINNED: a list (or set, or package) in minted content keeps the FIRST
    # emitter's contexts only, because finding the loss means walking a value that may contain
    # itself. It is an open defect with its own row (the class gen-merge has for agreeing
    # non-strings), not an exception. A repair turns this cell red, which is the point: it must be
    # noticed and the README sentence retired.
    test-open-defect-a-collapsed-list-keeps-the-first-emitters-contexts-only = {
      expr =
        map ctxN
          (mint (withKinds [
            (em "a" { content.l = [ "x" ]; })
            (em "b" { content.l = [ ca ]; })
          ])).nodes.n.content.l;
      expected = [ 0 ];
    };

    # ── REAL DERIVATIONS IN MINTED CONTENT (ADR-0034) ──
    # A real nixpkgs package (`pkgs.hello`) is served as minted content without deep-walking its
    # lazy derivation graph (top-level, in a record, or in a list), compared by `outPath` alone on
    # top-level collapse, and checked for store-context preservation across `outPath` (and
    # `__toString` when present) in site-deterministic order.
    test-real-derivation-singleton-served = {
      expr =
        let
          r = mint (withKinds [ (em "s1" { content.pkg = pkgs.hello; }) ]);
        in
        {
          isDrv = (r.nodes.n.content.pkg.type or null) == "derivation";
          outPathEq = r.nodes.n.content.pkg.outPath == pkgs.hello.outPath;
          ctx = ctxN r.nodes.n.content.pkg.outPath;
          sites = r.sites.n;
        };
      expected = {
        isDrv = true;
        outPathEq = true;
        ctx = 1;
        sites = [ "s1" ];
      };
    };
    test-real-derivation-string-control = {
      expr =
        let
          r = mint (withKinds [ (em "s1" { content.pkg = "${pkgs.hello}"; }) ]);
        in
        {
          valEq = r.nodes.n.content.pkg == pkgs.hello.outPath;
          ctx = ctxN r.nodes.n.content.pkg;
        };
      expected = {
        valEq = true;
        ctx = 1;
      };
    };
    test-real-derivation-same-outpath-collapses = {
      expr =
        let
          r = mint (withKinds [
            (em "s1" { content.pkg = pkgs.hello; })
            (em "s2" { content.pkg = pkgs.hello; })
          ]);
        in
        {
          outPathEq = r.nodes.n.content.pkg.outPath == pkgs.hello.outPath;
          ctx = ctxN r.nodes.n.content.pkg.outPath;
          sites = r.sites.n;
        };
      expected = {
        outPathEq = true;
        ctx = 1;
        sites = [
          "s1"
          "s2"
        ];
      };
    };
    test-real-derivation-nested-in-record-and-list-singletons-served = {
      expr =
        let
          rRec = mint (withKinds [
            (em "s1" {
              content.cfg = {
                pkg = pkgs.hello;
              };
            })
          ]);
          rList = mint (withKinds [ (em "s1" { content.pkgs = [ pkgs.hello ]; }) ]);
        in
        {
          recOutEq = rRec.nodes.n.content.cfg.pkg.outPath == pkgs.hello.outPath;
          recCtx = ctxN rRec.nodes.n.content.cfg.pkg.outPath;
          listOutEq = (builtins.head rList.nodes.n.content.pkgs).outPath == pkgs.hello.outPath;
          listCtx = ctxN (builtins.head rList.nodes.n.content.pkgs).outPath;
        };
      expected = {
        recOutEq = true;
        recCtx = 1;
        listOutEq = true;
        listCtx = 1;
      };
    };
    test-real-derivation-outpath-as-identifier-and-relatum = {
      expr =
        let
          r = mint (withKinds [
            (em "s0" {
              pass = 0;
              identifier = pkgs.hello.outPath;
            })
            (em "s1" {
              pass = 1;
              identifier = "consumer";
              relata.dep = pkgs.hello.outPath;
            })
          ]);
        in
        {
          nodeCount = builtins.length (builtins.attrNames r.nodes);
          edgeCount = builtins.length r.edges;
          edgeToCtx = ctxN (builtins.head r.edges).to;
        };
      expected = {
        nodeCount = 2;
        edgeCount = 1;
        edgeToCtx = 1;
      };
    };
    test-built-fod-contextful-kept-before-plain-twin-served = {
      expr =
        let
          r = mint (withKinds [
            (em "s1" { content.pkg = fod1; })
            (em "s2" { content.pkg = plainDrv; })
          ]);
        in
        {
          ctx = ctxN r.nodes.n.content.pkg.outPath;
          sites = r.sites.n;
        };
      expected = {
        ctx = 1;
        sites = [
          "s1"
          "s2"
        ];
      };
    };
    test-derivation-with-toString-contextful-kept-before-plain-twin-served = {
      expr =
        let
          r = mint (withKinds [
            (em "s1" { content.pkg = fod1Str; })
            (em "s2" { content.pkg = plainDrvStr; })
          ]);
        in
        ctxN r.nodes.n.content.pkg.outPath;
      expected = 1;
    };
    test-derivation-with-toString-same-outpath-kept-toString-ctx-served = {
      expr =
        let
          r = mint (withKinds [
            (em "s1" { content.pkg = fod1ToStrCtx; })
            (em "s2" { content.pkg = fod1Str; })
          ]);
        in
        ctxN (toString r.nodes.n.content.pkg);
      expected = 1;
    };
    # Swapped P1 order: bare contextful derivation kept before a twin carrying `__toString = _: "plain"` serves.
    test-derivation-bare-before-plain-toString-twin-served = {
      expr =
        let
          r = mint (withKinds [
            (em "s1" { content.pkg = fod1; })
            (em "s2" {
              content.pkg = fod1 // {
                __toString = _: "plain";
              };
            })
          ]);
        in
        {
          outCtx = ctxN r.nodes.n.content.pkg.outPath;
          strCtx = ctxN (toString r.nodes.n.content.pkg);
        };
      expected = {
        outCtx = 1;
        strCtx = 1;
      };
    };
    # Equal site text in the same pass falls back to arrival order: contextful before contextless serves.
    test-same-site-text-arrival-order-contextful-first-served = {
      expr =
        let
          r = mint (withKinds [
            (em "same" { content.pkg = fod1; })
            (em "same" { content.pkg = plainDrv; })
          ]);
        in
        {
          ctx = ctxN r.nodes.n.content.pkg.outPath;
          sites = r.sites.n;
        };
      expected = {
        ctx = 1;
        sites = [
          "same"
          "same"
        ];
      };
    };
    # Nested identical bare derivations inside colliding composites (record and list) are served, as on main.
    test-nested-same-derivation-in-colliding-composite-served = {
      expr =
        let
          rRec = mint (withKinds [
            (em "s1" { content.p.q = fod1; })
            (em "s2" { content.p.q = fod1; })
          ]);
          rList = mint (withKinds [
            (em "s1" { content.p = [ fod1 ]; })
            (em "s2" { content.p = [ fod1 ]; })
          ]);
        in
        {
          recCtx = ctxN rRec.nodes.n.content.p.q.outPath;
          listCtx = ctxN (builtins.head rList.nodes.n.content.p).outPath;
        };
      expected = {
        recCtx = 1;
        listCtx = 1;
      };
    };
    # Two sets with `type = "derivation"` and a non-string `outPath` (a path), one carrying an extra
    # attribute, compare equal under Nix `==` and are served in both emitter orders, as on main.
    test-non-string-outpath-derivation-shaped-extra-attr-collapses-served = {
      expr =
        let
          withExtra = {
            type = "derivation";
            outPath = /etc;
            extra = 1;
          };
          withoutExtra = {
            type = "derivation";
            outPath = /etc;
          };
          rA = mint (withKinds [
            (em "s1" { content.d = withExtra; })
            (em "s2" { content.d = withoutExtra; })
          ]);
          rB = mint (withKinds [
            (em "s1" { content.d = withoutExtra; })
            (em "s2" { content.d = withExtra; })
          ]);
        in
        {
          aOut = rA.nodes.n.content.d.outPath == /etc;
          aExtra = rA.nodes.n.content.d.extra;
          bOut = rB.nodes.n.content.d.outPath == /etc;
          bHasExtra = rB.nodes.n.content.d ? extra;
        };
      expected = {
        aOut = true;
        aExtra = 1;
        bOut = true;
        bHasExtra = false;
      };
    };
    # Whole-record deep forcing terminates on pointer-shared two-set and derivation-bearing cycles, as on main.
    test-two-set-cycle-and-derivation-cycle-collapses-served = {
      expr =
        let
          twoA = {
            b = twoB;
            tag = "a";
          };
          twoB = {
            a = twoA;
            tag = "b";
          };
          drvCycle = {
            self = drvCycle;
            drv = fod1;
          };
          rTwo = mint (withKinds [
            (em "s1" { content.c = twoA; })
            (em "s2" { content.c = twoA; })
          ]);
          rDrv = mint (withKinds [
            (em "s1" { content.c = drvCycle; })
            (em "s2" { content.c = drvCycle; })
          ]);
        in
        {
          twoTag = rTwo.nodes.n.content.c.b.a.tag;
          drvCtx = ctxN rDrv.nodes.n.content.c.self.drv.outPath;
        };
      expected = {
        twoTag = "a";
        drvCtx = 1;
      };
    };
    # Caller-visible laziness change: graph-shell forcing does not walk caller `content` payloads,
    # so throws inside unshared content fields, unread `outPath`s, or unread derivation body fields
    # are served until a consumer demands them.
    test-unread-content-poison-stays-unforced-until-read = {
      expr =
        let
          rScalar = mint (withKinds [ (em "s1" { content.bad = throw "unread-scalar"; }) ]);
          rComp = mint (withKinds [
            (em "s1" {
              content.r = {
                bad = throw "unread-composite";
              };
            })
          ]);
          rDrvOut = mint (withKinds [
            (em "s1" {
              content.bad = {
                type = "derivation";
                outPath = throw "unread-outPath";
              };
            })
          ]);
          rDrvBody = mint (withKinds [
            (em "s1" {
              content.pkg = pkgs.hello // {
                extra = throw "unread-body";
              };
            })
          ]);
          rDrvBodyCollapse = mint (withKinds [
            (em "s1" {
              content.pkg = pkgs.hello // {
                extra = throw "unread-body-1";
              };
            })
            (em "s2" {
              content.pkg = pkgs.hello // {
                extra = throw "unread-body-2";
              };
            })
          ]);
          rBesideCollapse = mint (withKinds [
            (em "s1" {
              content = {
                pkg = pkgs.hello;
                poison = throw "unread-sibling";
              };
            })
            (em "s2" { content.pkg = pkgs.hello; })
          ]);
        in
        {
          scalarKeys = builtins.attrNames rScalar.nodes.n.content;
          compKeys = builtins.attrNames rComp.nodes.n.content;
          drvOutKeys = builtins.attrNames rDrvOut.nodes.n.content;
          drvBodyOutEq = rDrvBody.nodes.n.content.pkg.outPath == pkgs.hello.outPath;
          drvBodyCollapseOutEq = rDrvBodyCollapse.nodes.n.content.pkg.outPath == pkgs.hello.outPath;
          besideKeys = builtins.attrNames rBesideCollapse.nodes.n.content;
        };
      expected = {
        scalarKeys = [ "bad" ];
        compKeys = [ "r" ];
        drvOutKeys = [ "bad" ];
        drvBodyOutEq = true;
        drvBodyCollapseOutEq = true;
        besideKeys = [
          "pkg"
          "poison"
        ];
      };
    };
    # Colliding pointer-shared cycles and shared DAGs keep C++ `deepSeq` visited-pointer handling.
    test-shared-cycle-and-dag-collapses-served = {
      expr =
        let
          rCyc = mint (withKinds [
            (em "s1" { content.c = sharedCycle; })
            (em "s2" { content.c = sharedCycle; })
          ]);
          rDag = mint (withKinds [
            (em "s1" { content.d = dag24; })
            (em "s2" { content.d = dag24; })
          ]);
        in
        {
          cyc = builtins.isAttrs rCyc.nodes.n.content.c;
          dag = builtins.isAttrs rDag.nodes.n.content.d;
        };
      expected = {
        cyc = true;
        dag = true;
      };
    };
  };
}
