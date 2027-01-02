# The least Herbrand model of a DEFINITE program — `lfp T_P` — in two constructions behind one
# routing door.
#
# THEORY. van Emden & Kowalski 1976 give the immediate-consequence operator `T_P` and its least
# fixpoint as the meaning of a definite (negation-free) program; Apt, Blair & Walker 1988 build
# the stratified iteration on top of it. ★ THE FIRST ATTRIBUTION IS UNCHECKED — this project does
# not hold van Emden & Kowalski, so the name is standard usage rather than a citation read against
# a source. Apt, Blair & Walker IS held. What this surface computes is fixed by the code and the
# suites either way; only the attribution is open. This surface computes only that least fixpoint. Negation
# never reaches here: the alternating fixpoint hands this door a REDUCT, which is definite by
# construction, so every rule below has a purely positive body.
#
# ── ITERATIVE ENCODINGS ONLY, AND WHY IT IS A CONSTRUCTION RATHER THAN A STYLE ──
# A loop written as a self-applying lambda costs one evaluator frame per iteration — Nix does not
# reuse the frame of a call in tail position — so a per-atom recursion's descent depth IS its
# iteration count, and past the call-depth guard it aborts. That abort is NOT a throw: `tryEval`
# does not contain it, so no in-language assertion can observe one and no caller can recover from
# one. Both arms below are therefore flat: one is a C-level closure and the other a C-level fold.
#
# ── THE ROUND BOUND IS A THEOREM, NOT A CAP ──
# `T_P` is monotone and the iteration from ∅ is increasing, so every round that is not the last
# adds at least one atom to a set bounded by the Herbrand base. At most `|atoms|` rounds can be
# productive, and one further round observes that none was. `|atoms| + 1` is therefore the number
# of steps the recursion would itself have taken — a fact about the fixpoint, not a budget on
# what a caller may express, and nothing here refuses a program for reaching it. A cap would be
# the other thing: a number chosen to bound cost, which turns cost into correctness.
#
# ── THE DOOR TAKES A STARTING SET, WHICH IS AN AUGMENTED PROGRAM'S FIXPOINT WEARING A PARAMETER ──
# `lfp_{⊇seed} T_P` — the least fixpoint taken from `seed` rather than from `∅`. An EMPTY starting
# set is the ordinary least model, so nothing about the un-seeded case moves.
#
# ★ THE STARTING SET'S CARRIER IS `2^{HB}`, AND A PAYLOAD IS REFUSED RATHER THAN CANONICALISED. A
# starting set is a SET OF GROUND ATOMS, written in the encoding this file both PRODUCES and
# COMPARES — an attribute set whose every value is `true`. That is not a convention: `well-founded`'s
# outer alternating loop tests its own fixpoint with `==` on `derived`, so the value a member carries
# is part of what the library compares, and `true` is the member's representative rather than a
# payload it holds. A seed outside that carrier is REFUSED at both arm heads (`seedDefect`), because
# the two arms compute different things about it — the closure arm reads a member's NAME and rebuilds
# the answer canonically, the round arm carries the VALUE through — so neither the termination
# argument above nor the two-arm equivalence below covers one. Canonicalising it instead would ADMIT
# a value outside the carrier and silently reinterpret it, which deletes a caller's belief with no
# signal; refusing says so.
#
# THEORY, and the two halves are cited apart because they are two claims. Van Gelder 1993
# Definition 4.1 makes an adjoined literal set a PARAMETER of the immediate-consequence
# transformation, in its own words — negative literals "can be treated as 'additional EDB
# relations' in a Horn program, whose facts are given by Ī" — and VG93 Definition 4.2 takes the
# least fixpoint of that augmented operator FROM ∅. The step from an AUGMENTED program to a SEEDED
# fixpoint is not the paper's and is not claimed as such: a fact has no negative body, so it
# survives every reduct and is derived in the first round from any starting set, which makes
#
#   lfp T_{(P ∪ facts(S))/M}  =  lfp_{⊇S} T_{P/M}      exactly, for every M
#
# ⇒ THE AUGMENTATION IS THE PRIMARY'S; THE EQUIVALENCE IS THIS LIBRARY'S, and saying which is which
# is the difference between citing a paper and claiming it.
#
# ★ A UNION AFTER THE FIXPOINT WOULD BE WRONG RATHER THAN MERELY WEAKER, and that is why the
# parameter sits where it does. On `P = { q :- a }` with `a` supplied, `lfp T_{P/J} ∪ {a}` is `{a}`
# and `q` is NEVER DERIVED. The atom has to be a premise, not an afterthought.
#
# ── THE TWO ARMS ARE COMPLEMENTARY, AND THE ROUTING IS ON THE PROGRAM ──
# The unary arm is depth-immune and cannot express a conjunctive body; the round arm expresses
# every program and pays a round loop for it. Measured at equal answer on unary input, the round
# loop costs 16.9× the closure at 258 rounds and the factor widens with depth — which is the
# price of conjunctivity, paid only where a program actually is conjunctive. So the door routes
# on the program's own body arity and never on a caller's request.
{ prelude }:
let
  # THE FORCING DISCIPLINE, WRITTEN SO IT CANNOT GO PARTIAL. `foldl'` forces its accumulator to
  # weak head normal form, which for a record is the record and not its fields — so a field
  # written every round and read in none accumulates one update thunk per round, and forcing that
  # chain at the end spends stack per link and aborts. The measured shapes of that failure are
  # two, not one: where the chain passes through a call it exhausts the call-depth guard, and
  # where it is pure operator it goes straight to the C stack with no guard in front of it. An
  # engine armed for one signature misses the other.
  #
  # A PARTIAL FIX IS INDISTINGUISHABLE FROM NO FIX, so the forcing is derived from the
  # accumulator's OWN fields rather than from a list of names maintained beside it: a field added
  # later is forced without anyone re-applying the discipline, and a strict read of one field by
  # the loop's control flow — which does force that field, and only that field — cannot be
  # mistaken for coverage of the rest.
  forceFields = acc: prelude.foldl' (a: v: builtins.seq v a) null (prelude.attrValues acc);

  # THE CARRIER, AS A PREDICATE. `derived` is a set of ground atoms in the canonical encoding this
  # library both PRODUCES (`genAttrs … (_: true)`) and COMPARES (`==`, at well-founded.nix's outer
  # fixpoint test), so `true` is the member's representative and not a payload it carries. The reason
  # is RETURNED and the arm raises it, which is `carrierDefect`'s shape: a guard that only throws is
  # a guard whose message no cell can assert.
  #
  # It names the offending ATOMS and the first one's TYPE and never RENDERS a value, for
  # `carrierDefect`'s reason — rendering is an abort no caller can catch.
  #
  # ★★ NOT TOTAL, AND THE BOUND IS THE LANGUAGE'S, SO IT IS STATED RATHER THAN CLAIMED AWAY. The
  # check forces each seed value to WHNF and no further, which is the minimum a membership question
  # needs and more than the closure arm forced before it (that arm read only `attrNames`). On a
  # ⊥-valued seed the two bottoms part company: a `throw`-valued member becomes a `tryEval`-catchable
  # refusal, which is what was intended, while an `abort`-valued one becomes an UNCATCHABLE abort.
  # Wrapping the comparison in `tryEval` would buy the throw case a by-name refusal at the cost of
  # the caller's own message and would leave the abort case irreducible and still needing this
  # paragraph — it pays a real cost and discharges nothing. `abort` is the language's ceiling, and a
  # real ceiling is stated.
  seedDefect =
    seed:
    if !builtins.isAttrs seed then
      "gen-scope: the seed is a ${builtins.typeOf seed} rather than a set of ground atoms — `lfp_{⊇S} T_P` is taken over subsets of the Herbrand base, and a starting set is written as an attribute set whose every value is `true`"
    else
      let
        offenders = builtins.filter (a: seed.${a} != true) (prelude.attrNames seed);
      in
      if offenders == [ ] then
        null
      else
        "gen-scope: the seed carries a value on ${builtins.toJSON offenders}, the first of them a ${
          builtins.typeOf seed.${prelude.head offenders}
        }. A starting set is a SET OF GROUND ATOMS and `true` is the only value a member takes, so a payload is REFUSED rather than canonicalised: the closure arm reads a member's NAME and the round arm carries its VALUE through, so the two compute different things about a value the carrier does not contain";

  # ── ARM: THE CLOSURE ──
  # `builtins.genericClosure` is a C-level worklist: it holds its done-set outside the evaluator,
  # so it carries no accumulator, spends no frame per step and has no round to force. Its
  # operator sees ONE item and never the accumulated set, and that is exactly why it cannot
  # decide a conjunctive body — "is every conjunct derived" is a question about the set.
  #
  # IT REFUSES CONJUNCTIVE INPUT BY NAME rather than answering a different program. The door
  # never routes one here, so this refusal is reachable only by a caller binding the arm
  # directly — which is the case it exists for: a caller who has bound the arm by name has
  # asserted a property of their program, and the refusal is where that assertion is checked.
  #
  # ★ THE PROGRAM IS CHECKED BEFORE THE SEED, AND THE ORDER IS OBSERVABLE AT EXACTLY ONE CALL — a
  # directly bound closure arm with a conjunctive program AND a seed outside the carrier. The door
  # never routes a conjunctive program here, so no other caller can see it. That caller is owed the
  # unary-only refusal FIRST, because fixing their seed would not make this arm answer: the
  # unary-only message sends them back to the door, which routes them to `leastModelRounds`, whose
  # seed refusal then fires from the arm that would actually have answered. Seed-first costs them a
  # second round trip and says nothing about why they were on the wrong arm.
  leastModelUnary =
    { program, seed }:
    let
      conjunctive = builtins.filter (r: prelude.length r.pos > 1) program.rules;
      offender = prelude.head conjunctive;
      defect = seedDefect seed;
      # The seeded atoms join the program's own facts, which is the whole of the seeding on this
      # arm: `genericClosure` starts from the union and propagates through the same index, so a
      # seeded atom that appears in a body derives its heads exactly as a fact would.
      facts =
        prelude.concatMap (r: prelude.optional (r.pos == [ ]) r.head) program.rules
        ++ prelude.attrNames seed;
      # body atom → the heads one step derives from it.
      index = prelude.mapAttrs (_: rs: map (r: r.head) rs) (
        builtins.groupBy (r: prelude.head r.pos) (
          builtins.filter (r: prelude.length r.pos == 1) program.rules
        )
      );
      closure = builtins.genericClosure {
        startSet = map (atom: { key = atom; }) facts;
        operator = item: map (atom: { key = atom; }) (index.${item.key} or [ ]);
      };
    in
    if conjunctive != [ ] then
      throw "gen-scope: leastModelUnary is unary-only: the rule for '${offender.head}' has a positive body of arity ${toString (prelude.length offender.pos)}"
    else if defect != null then
      throw defect
    else
      {
        derived = prelude.genAttrs (map (item: item.key) closure) (_: true);
        # `genericClosure` runs to closure or not at all; there is no partial state it could
        # return. The flag is carried on both arms so a consumer reads one shape.
        converged = true;
        # The round count is NOT observable on this arm and is absent rather than zero:
        # `genericClosure` keeps its done-set in C++, so the work it does appears in none of the
        # evaluator's counters. A zero here would read as "no work", which is a different claim.
        work = {
          arm = "unary";
        };
      };

  # ── ARM: THE ROUND LOOP ──
  # One `T_P` application per round over a flat fold. General conjunctive bodies: `prelude.all`
  # over the body short-circuits at the first unsatisfied conjunct, which is why body arity is
  # not where this arm's cost lives — the cost is on the round axis, and a round is a step of
  # derivation depth.
  #
  # ONE-WATCH SEMI-NAIVE INDEX, SMALL-PROGRAM THRESHOLD & QUADRATIC SET-COPY RESIDUAL:
  # For programs with > 8 rules, `leastModelRounds` indexes each non-fact rule only by its first
  # positive body atom (`head r.pos`) and re-watches on `firstUnsatisfied` (via iterative
  # `builtins.genericClosure`, so long bodies do not recurse on the call stack) when woken.
  # Each round > 0 inspects only rules woken by `acc.frontier` and forces the exact same prefix
  # of `r.pos` as `builtins.all`, eliminating the O(R * rounds) rule re-scan (linearizing thunks,
  # calls, `values.bytes`, `envs.bytes`).
  #
  # Threshold `> 8` rules: measured on 1, 2, 4, 8 two-body rules, building the watch index adds
  # +164 / +210 / +202 / +249 thunks and +6.8 KB..+12.1 KB per program (+41,880 thunks and
  # +2.42 MB per 1,000 4-rule conjunctive programs), whereas keeping the unindexed scan for <= 8
  # rules preserves 0% regression on small programs. On deep chains indexing wins strictly by
  # 16 rules; on shallow (1-2 round) 9-30 rule programs the one-time index still adds a small
  # absolute overhead (~+30-50% thunks, up to ~2.8x in worst shallow cases).
  #
  # Residual: `acc.derived // newlySet` still copies the growing `derived` attrset each round, so
  # `sets.bytes` scales as Θ(depth²) on deep conjunctive chains (e.g. 570 KB at 256, 4.60 MB at
  # 1,024, 56.1 MB at 4,096 on recursive two-body chains).
  leastModelRounds =
    { program, seed }:
    let
      defect = seedDefect seed;
      # One round per atom plus the detection round — the theorem's own bound, above. The SEED does
      # not widen it: seeded atoms are present at round zero, so no round is ever spent adding one,
      # and the rounds that do fire still add only atoms some rule heads.
      roundBound = program.atoms ++ [ null ];
      useIndex = builtins.length program.rules > 8;

      facts = builtins.filter (r: r.pos == [ ]) program.rules;
      nonFacts = builtins.filter (r: r.pos != [ ]) program.rules;
      staticWatches = builtins.groupBy (r: builtins.head r.pos) nonFacts;

      firstUnsatisfied =
        derived: pos:
        let
          len = builtins.length pos;
          closure = builtins.genericClosure {
            startSet = [
              {
                key = 0;
                miss = null;
              }
            ];
            operator =
              item:
              if item.miss != null || item.key == len then
                [ ]
              else
                let
                  atom = builtins.elemAt pos item.key;
                in
                if derived ? ${atom} then
                  [
                    {
                      key = item.key + 1;
                      miss = null;
                    }
                  ]
                else
                  [
                    {
                      key = item.key + 1;
                      miss = atom;
                    }
                  ];
          };
          last = builtins.elemAt closure (builtins.length closure - 1);
        in
        last.miss;

      stepUnindexed =
        acc:
        if acc.done then
          acc
        else
          let
            fired = prelude.concatMap (
              r: prelude.optional (prelude.all (atom: acc.derived ? ${atom}) r.pos) r.head
            ) program.rules;
            newly = builtins.filter (atom: !(acc.derived ? ${atom})) fired;
          in
          {
            derived = acc.derived // prelude.genAttrs newly (_: true);
            done = newly == [ ];
            rounds = acc.rounds + 1;
          };

      stepIndexed =
        acc:
        if acc.done then
          acc
        else
          let
            triggers = if acc.rounds == 0 then builtins.attrNames seed else acc.frontier;
            woken =
              (if acc.rounds == 0 then facts else [ ])
              ++ prelude.concatMap (
                atom: (staticWatches.${atom} or [ ]) ++ (acc.dynWatches.${atom} or [ ])
              ) triggers;
            evaled = map (
              r:
              let
                miss = firstUnsatisfied acc.derived r.pos;
              in
              if miss == null then
                {
                  fired = r.head;
                  rewatch = null;
                }
              else
                {
                  fired = null;
                  rewatch = {
                    atom = miss;
                    rule = r;
                  };
                }
            ) woken;
            fired = prelude.concatMap (x: prelude.optional (x.fired != null) x.fired) evaled;
            rewatches = prelude.concatMap (x: prelude.optional (x.rewatch != null) x.rewatch) evaled;
            newly = builtins.filter (atom: !(acc.derived ? ${atom})) fired;
            newlySet = prelude.genAttrs newly (_: true);
            frontier = builtins.attrNames newlySet;
            newDyn =
              if rewatches == [ ] then
                acc.dynWatches
              else
                let
                  grouped = builtins.mapAttrs (
                    atom: items: (acc.dynWatches.${atom} or [ ]) ++ map (x: x.rule) items
                  ) (builtins.groupBy (x: x.atom) rewatches);
                in
                # Force every updated watch-list spine to WHNF on the round it is built; `forceFields`
                # only forces `acc.dynWatches` itself, so unforced `(old ++ new)` chains would otherwise
                # stack-overflow when a late-derived shared atom wakes thousands of rules at once.
                builtins.foldl' (d: l: builtins.seq l d) (acc.dynWatches // grouped) (builtins.attrValues grouped);
          in
          {
            derived = acc.derived // newlySet;
            # The fixpoint test reads what the round PRODUCED, not the size of what it holds:
            # `T_P` is monotone from ∅, so a round that adds nothing is the fixpoint.
            done = frontier == [ ];
            rounds = acc.rounds + 1;
            inherit frontier;
            dynWatches = newDyn;
          };

      final =
        if useIndex then
          prelude.iterateBounded forceFields stepIndexed {
            derived = seed;
            done = false;
            rounds = 0;
            frontier = [ ];
            dynWatches = { };
          } roundBound
        else
          prelude.iterateBounded forceFields stepUnindexed {
            derived = seed;
            done = false;
            rounds = 0;
          } roundBound;
    in
    # This arm asserts nothing about the program — it expresses every one — so the seed is its first
    # and only refusal, and the same reason the closure arm raises.
    if defect != null then
      throw defect
    else
      {
        inherit (final) derived;
        # An unconverged result is INVALID, never merely slow, and it is visible on the value
        # rather than inferable from a cost. Under the bound above it is unreachable; carrying it
        # is what makes that an observation instead of an assumption.
        converged = final.done;
        work = {
          arm = "conjunctive";
          inherit (final) rounds;
        };
      };

  # ── THE DOOR ──
  # The routing decision is ONE function of the program, and everything that needs to know which
  # arm answered reads it rather than re-deriving it — a second derivation is a second place the
  # decision lives, and two of them agree only for as long as someone keeps them in step.
  armFor = program: if program.unaryBodies then "unary" else "conjunctive";

  # The delegation is an identity rather than a wrapper, so an arm bound by name is the same
  # function the door would have chosen.
  #
  # ★ A STRICT PATTERN, AND `seed` CARRIES NO DEFAULT. A defaulted empty seed is the shape this
  # library's own consumer spent a whole revision removing: a caller who forgets the starting set
  # gets the un-seeded answer silently, and an un-seeded fixpoint FALSELY REFUSES where the seeded
  # one admits. Absence is a decision, so the caller makes it — the first pass supplies `{ }` and
  # says so.
  leastModel =
    {
      program,
      seed,
    }:
    if armFor program == "unary" then
      leastModelUnary { inherit program seed; }
    else
      leastModelRounds { inherit program seed; };

  # ── THE WHY-PROVENANCE MODEL: `lfp` OVER Irr(K_Why) RATHER THAN OVER B ──
  # The same immediate-consequence operator, with each atom carrying the minimal why-provenance of its
  # derivation instead of a bit (Green, Karvounarakis & Tannen 2007 Def 5.5, naive Kleene from 0;
  # Cheney, Chiticariu & Tan 2009 §5: `x + y = Min(x ∪ y)`, `x · y = Min(x ⊎ y)`). A value is a set of
  # witness sets, each a set of opaque STRING elements; the caller names what an element is.
  #
  # CANONICAL FORM, which is also the stop test: a witness set is its elements sorted and deduplicated;
  # a value is an antichain under ⊆ of those sets, sorted by `toJSON` of each set. `0 = [ ]` and
  # `1 = [ [ ] ]`. Two rounds whose canonical values are `==` are the fixpoint.
  #
  # ★ THE ROUND DOES NOT STOP AT THE FIRST DERIVATION. A value can shrink after it is first derived (a
  # later, shorter derivation absorbs an earlier, longer one), so the stop test is equality of the
  # annotations, never of the support.
  #
  # ★ THE BOUND IS `|atoms| + 1` ROUNDS, AND EXCEEDING IT IS REFUSED AS AN ENGINE DEFECT, never read
  # as a cap — the doctrine at the head of this file.
  #
  # REFUSED BY NAME: a negative literal (the semiring has no negation; GKT07 §10), a fact with no
  # annotation (defaulting it to `1` claims the empty instance as its witness), and a fact annotated
  # `0` (it would leave `derived` while `leastModel` keeps it, breaking support parity).
  whyModel =
    annotation: program:
    let
      asSet =
        xs:
        builtins.listToAttrs (
          map (x: {
            name = x;
            value = null;
          }) xs
        );
      subsetOf =
        a: b:
        let
          bs = asSet b;
        in
        builtins.all (x: bs ? ${x}) a;
      # Min, then the canonical order: sets keyed by `toJSON`, which sorts and deduplicates them.
      canon =
        v:
        let
          sets = builtins.attrValues (
            builtins.listToAttrs (
              map (
                s:
                let
                  c = builtins.attrNames (asSet s);
                in
                {
                  name = builtins.toJSON c;
                  value = c;
                }
              ) v
            )
          );
        in
        builtins.filter (
          s: !(builtins.any (o: builtins.length o < builtins.length s && subsetOf o s) sets)
        ) sets;
      zero = [ ];
      one = [ [ ] ];
      plus = x: y: canon (x ++ y);
      times = x: y: canon (builtins.concatMap (a: map (b: a ++ b) y) x);

      negative = builtins.filter (r: r.neg != [ ]) program.rules;
      facts = builtins.filter (r: r.pos == [ ] && r.neg == [ ]) program.rules;
      unannotated = builtins.filter (r: !(annotation ? ${r.head})) facts;
      zeroFacts = builtins.filter (r: annotation ? ${r.head} && canon annotation.${r.head} == zero) facts;
      isValue =
        v: builtins.isList v && builtins.all (s: builtins.isList s && builtins.all builtins.isString s) v;
      malformed = builtins.filter (a: !(isValue annotation.${a})) (builtins.attrNames annotation);
      factHeads = asSet (map (r: r.head) facts);
      stray = builtins.filter (a: !(factHeads ? ${a})) (builtins.attrNames annotation);
      byHead = builtins.groupBy (r: r.head) program.rules;

      step =
        acc:
        if acc.done then
          acc
        else
          let
            valueOf = atom: acc.annotations.${atom} or zero;
            ruleValue =
              r:
              if r.pos == [ ] then
                canon annotation.${r.head}
              else
                builtins.foldl' (v: b: times v (valueOf b)) one r.pos;
            summed = builtins.mapAttrs (_: rs: builtins.foldl' (v: r: plus v (ruleValue r)) zero rs) byHead;
            next = builtins.removeAttrs summed (
              builtins.filter (a: summed.${a} == zero) (builtins.attrNames summed)
            );
          in
          {
            annotations = next;
            done = next == acc.annotations;
            rounds = acc.rounds + 1;
          };
      final = prelude.iterateBounded forceFields step {
        annotations = { };
        done = false;
        rounds = 0;
      } (program.atoms ++ [ null ]);
    in
    if negative != [ ] then
      throw "gen-scope: whyModel refuses the negative literal(s) ${builtins.toJSON (builtins.head negative).neg} in the rule for '${(builtins.head negative).head}': why-provenance over a semiring is defined for definite programs only, and a negated body has no annotation"
    else if !builtins.isAttrs annotation then
      throw "gen-scope: whyModel's annotation is a ${builtins.typeOf annotation}, not an attribute set of fact -> [ [ string ] ]"
    else if malformed != [ ] then
      throw "gen-scope: whyModel's annotation for ${builtins.toJSON malformed} is not a list of lists of strings: a why-provenance value is a set of witness sets"
    else if unannotated != [ ] then
      throw "gen-scope: whyModel has no annotation for the fact(s) ${
        builtins.toJSON (map (r: r.head) unannotated)
      }: a fact's why-provenance is the caller's to state, and defaulting it to [ [ ] ] would claim the empty instance as its witness"
    else if stray != [ ] then
      throw "gen-scope: whyModel has an annotation for ${builtins.toJSON stray}, which the program states as no fact: an annotation names a fact's witness, and a key naming none would be silently ignored"
    else if zeroFacts != [ ] then
      throw "gen-scope: whyModel refuses the fact(s) ${
        builtins.toJSON (map (r: r.head) zeroFacts)
      } annotated [ ] (zero): a fact with no witness would leave the derived set while leastModel keeps it"
    else if !final.done then
      throw "gen-scope: whyModel did not converge within |atoms| + 1 = ${
        toString (builtins.length program.atoms + 1)
      } rounds; the bound is a theorem about Irr(K_Why), so this is an engine defect and not a cap"
    else
      {
        inherit (final) annotations;
        derived = builtins.mapAttrs (_: _: true) final.annotations;
        converged = final.done;
        work = {
          arm = "why";
          inherit (final) rounds;
        };
      };

  # The arm names, as data, so a cell reads a closed enumeration rather than two string literals.
  armNames = [
    "unary"
    "conjunctive"
  ];
in
{
  inherit
    forceFields
    armFor
    armNames
    ;
  # Positional (R7 rule 4): `leastModel seed program`. The model is the
  # program's, so the program is the subject and goes last; the seed is the configuration the model
  # is taken under — the order the family's `solve interpretation program` keeps.
  leastModel = seed: program: leastModel { inherit program seed; };
  leastModelUnary = seed: program: leastModelUnary { inherit program seed; };
  leastModelRounds = seed: program: leastModelRounds { inherit program seed; };
  # Positional as `leastModel`: the annotation is the configuration, the program the subject.
  inherit whyModel;
}
