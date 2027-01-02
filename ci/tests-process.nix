# THE PER-PROCESS RUNNER — a program that evaluates each cell in `tests-process-cells.nix` in its
# OWN evaluator process and asserts on the EXIT STATUS and the printed value.
#
# ★ WHY A PROGRAM AND NOT A THIRD nix-unit OUTPUT. Every cell here observes an abort `tryEval` does
# not catch. nix-unit catches such an abort per cell in its own C++ loop and a sibling cell survives
# it (measured), so the reason is not that a hosting suite would lose its
# other cells; it is the verdict's SHAPE — an exit status, a Nix channel on stderr and the ABSENCE of
# a named refusal, which is a process predicate and this runner's own.
#
# ★ WHY A PROGRAM AND NOT A CHECK. The verdicts are an evaluator's abort channels, so they are
# evidence only for the evaluator that computed them. Inside a build sandbox that evaluator is a
# derivation input — one drvPath, one verdict, in every CI column. As
# `apps.<system>.tests-process` the cells call the `nix-instantiate` on PATH, and gen-harness's
# `ci --tests-process` runs it in every column of `evaluators.yml`, refusing a program whose closure
# carries an evaluator — so none may enter it. Locally:
#   nix develop ./ci --command ci --tests-process
#
# ★ THE `hctl2` ARM PATCHES A COPY OF THE LIBRARY, AND THE PATCH IS ASSERTED TO LAND EXACTLY
# ONCE. The shadow ladder's seed — `shadow[1] = levelsRaw[1]` — is legal only because
# `levelsChecked[0]` IS `bottoms`, so `levelsRaw[1]` carries no seat in its transitive
# dependency. The control moves the seed one level up (`levelsRaw[2]`, whose checked predecessor
# CARRIES seats) and must die `infinite recursion encountered`: the seed LEVEL is load-bearing,
# and if a later revision ever seats level 0, the shipped seed becomes this arm's shape — this
# cell is what says so loudly. Its live control is the `lrp2-ctl` cell above it: the SAME
# fixture, the unpatched library, answering 3.
{ inputs, ... }:
{
  perSystem =
    { pkgs, ... }:
    {
      apps.tests-process.program = pkgs.writeShellScriptBin "tests-process" (
        ''
          set -e
          # The tools the body calls, declared rather than ambient — and never an evaluator.
          export PATH=${
            pkgs.lib.makeBinPath [
              pkgs.coreutils
              pkgs.git
              pkgs.gnugrep
              pkgs.gnused
              pkgs.jq
            ]
          }:$PATH
          export cells=${./tests-process-cells.nix} libSrc=${../lib}
          export genPreludeSrc=${inputs.gen-prelude} genGraphSrc=${inputs.gen-graph}
          export genAlgebraSrc=${inputs.gen-algebra} genIdentitySrc=${inputs.gen-identity}
          export nixpkgsSrc=${inputs.nixpkgs}
          # A FRESH working directory per run: the `hctl2` arm copies lib/ into the CWD, and a second
          # run in the same directory finds the first run's patched copy (measured).
          TMPDIR=$(mktemp -d) out=$(mktemp)
          export TMPDIR out
          trap 'rm -rf "$TMPDIR" "$out"' EXIT
          cd "$TMPDIR"
          # The evaluator the cells run under, from this process and the binary they call.
          echo "evaluator: $(nix-instantiate --version | sed -n 1p)"
          # A thunk count is defined only for a serial run, so the counted cells below (`statOf`, `callsOf`,
          # `statsRun`) are serial, and every other cell runs under the column's own evaluator,
          # Determinate's parallel one included. The options are resolved once (gen-harness `lib.serialEval`);
          # `evalArm` carries them only while NIX_SHOW_STATS is set, so a counted cell cannot run unpinned, nor
          # a correctness cell pinned.
          # shellcheck disable=SC1091
          source ${inputs.gen-harness.lib.serialEval { inherit pkgs; }}
          serialEvalOptions "$(command -v nix-instantiate)" || {
            echo "tests-process: CONTROL FAILED: the serial options of $(command -v nix-instantiate) could not be resolved" >&2
            exit 2
          }
          echo "tests-process: serial options: ''${SERIAL_EVAL[*]:-(none)}"
        ''
        + ''
                    export NIX_STATE_DIR=$TMPDIR/nix-state NIX_LOG_DIR=$TMPDIR/nix-log
                    ran=0
                    die() {
                      echo "tests-process: FAILED at cell $1: $2" >&2
                      exit 1
                    }
                    # evalArm <arm> <libdir>: runs one cell in its own process; leaves rc/val set. The
                    # value variable is `val`, never `out` — `out` is the derivation's own output path.
                    evalArm() {
                      rc=0
                      val=$(nix-instantiate ''${NIX_SHOW_STATS:+"''${SERIAL_EVAL[@]}"} --eval --strict --readonly-mode ''${3:+"$3"} \
                        --argstr arm "$1" \
                        --argstr retainedSrc "${./retained-reader.nix}" \
                        --argstr genPreludeSrc "$genPreludeSrc" \
                        --argstr genGraphSrc "$genGraphSrc" \
                        --argstr genAlgebraSrc "$genAlgebraSrc" \
                        --argstr genIdentitySrc "$genIdentitySrc" \
                        --argstr nixpkgsSrc "$nixpkgsSrc" \
                        --argstr libSrc "$2" \
                        "$cells" 2> "$TMPDIR/err") || rc=$?
                      ran=$((ran + 1))
                    }
                    answers() { # <arm> <libdir> <value>: exit 0 and exactly the hand-derived answer
                      evalArm "$1" "$2"
                      [ "$rc" -eq 0 ] || die "$1" "expected exit 0, got $rc"
                      [ "$val" = "$3" ] || die "$1" "expected value $3, got '$val'"
                    }
                    diesAnonymously() { # <arm> <libdir>: non-zero exit, division by zero, NO named refusal
                      evalArm "$1" "$2"
                      [ "$rc" -ne 0 ] || die "$1" "expected a death, got exit 0 with '$val'"
                      grep -q 'division by zero' "$TMPDIR/err" || die "$1" "death is not the division-by-zero channel"
                      if grep -q 'gen-scope:' "$TMPDIR/err"; then
                        die "$1" "death is NOT anonymous — a named refusal fired"
                      fi
                    }
                    # <arm> <libdir> <node>: non-zero exit, division by zero, AND the outer seat's
                    # context line naming the node — the positive twin of diesAnonymously on the same
                    # predicate, in the same run. `--show-trace` so a step with deep internal
                    # evaluation cannot push the context frame into the trace's truncated middle —
                    # and NEVER on diesAnonymously arms, where a full trace prints source snippets
                    # that could carry the literal `gen-scope:` from eval.nix's own throw texts and
                    # false-trip the absence assertion.
                    diesNamed() {
                      evalArm "$1" "$2" --show-trace
                      [ "$rc" -ne 0 ] || die "$1" "expected a death, got exit 0 with '$val'"
                      grep -q 'division by zero' "$TMPDIR/err" || die "$1" "death is not the division-by-zero channel"
                      grep -Fq "gen-scope: the outer seat is re-applying the walked member's step on '$3'" "$TMPDIR/err" || die "$1" "death does not carry the outer seat's context naming '$3'"
                    }
                    # <arm> <libdir>: the `nta` cycle price — non-zero exit, one of Nix's two anonymous
                    # aborts, and ZERO lines anchored `error: gen-scope[.:]` (which covers the
                    # `gen-scope.<entry>:` family). No `--show-trace`, per diesNamed's note: a full trace
                    # prints source frames that can carry a throw text.
                    diesOnNixAbort() {
                      evalArm "$1" "$2"
                      [ "$rc" -ne 0 ] || die "$1" "expected a death, got exit 0 with '$val'"
                      grep -Eq 'max-call-depth exceeded|infinite recursion encountered' "$TMPDIR/err" || die "$1" "death is neither Nix abort channel"
                      if grep -Eq 'error: gen-scope[.:]' "$TMPDIR/err"; then
                        die "$1" "death is NOT anonymous — a named refusal fired"
                      fi
                      grep -Eo 'max-call-depth exceeded|infinite recursion encountered' "$TMPDIR/err" | head -n 1 > "$TMPDIR/channel-$1"
                    }
                    # Same anonymous-abort check for stack overflow across Nix, Determinate, and Lix.
                    diesOnStackOverflow() {
                      evalArm "$1" "$2"
                      [ "$rc" -ne 0 ] || die "$1" "expected a stack overflow, got exit 0 with '$val'"
                      grep -Eq 'max-call-depth exceeded|infinite recursion encountered|stack overflow' "$TMPDIR/err" || die "$1" "death is not a stack-overflow abort"
                      if grep -Eq 'error: gen-scope[.:]' "$TMPDIR/err"; then
                        die "$1" "death is NOT anonymous — a named refusal fired"
                      fi
                    }
                    # <arm> <stat>: runs one cell with the evaluator's statistics on, requires exit 0, and
                    # leaves the process's own count `<stat>` in `stat` (`callsOf`: nrFunctionCalls in
                    # `calls`). A stats file with no count is a broken instrument and dies as one, never a zero.
                    statOf() {
                      export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
                      rm -f "$TMPDIR/stats"
                      evalArm "$1" "$libSrc"
                      unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
                      [ "$rc" -eq 0 ] || die "$1" "expected exit 0, got $rc"
                      stat=$(tr -d ' \n' < "$TMPDIR/stats" | grep -o "\"$2\":[0-9]*" | cut -d: -f2 || true)
                      [ -n "$stat" ] || die "$1" "the evaluator wrote no $2 to $TMPDIR/stats: cannot measure"
                      # The reading itself, so its spread across runs is visible in the plane's own output.
                      echo "$1: $2 $stat"
                    }
                    callsOf() {
                      statOf "$1" nrFunctionCalls
                      calls=$stat
                    }
                    # <arm>: one cell with the evaluator's statistics on, exit 0 required. Every count below is
                    # then read from that ONE stats file, so a cell's counters describe one evaluation.
                    statsRun() {
                      export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
                      rm -f "$TMPDIR/stats"
                      evalArm "$1" "$libSrc"
                      unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
                      [ "$rc" -eq 0 ] || die "$1" "expected exit 0, got $rc"
                      statArm=$1
                      echo "$1: thunks and calls $(tr -d ' \n' < "$TMPDIR/stats" | grep -o '"nr\(Thunks\|FunctionCalls\)":[0-9]*' | tr '\n' ' ')"
                    }
                    # <key>: the top-level count `key`; <outer> <inner>: the count `inner` inside the stats
                    # object `outer` (`sets` `elements`, `list` `elements`), which `statOf`'s top-level read
                    # cannot reach. Zero matches or more than one is a broken instrument, and dies as one.
                    oneMatch() { # <what> <matches>
                      m=$(printf '%s\n' "$2" | grep -c . || true)
                      [ "$m" = 1 ] || die "$statArm" "the stats hold $m match(es) for $1, wanted exactly 1: cannot measure"
                    }
                    topStat() {
                      stat=$(tr -d ' \n' < "$TMPDIR/stats" | grep -o "\"$1\":[0-9]*" | cut -d: -f2 || true)
                      oneMatch "$1" "$stat"
                    }
                    nestedStat() {
                      obj=$(tr -d ' \n' < "$TMPDIR/stats" | grep -o "\"$1\":{[^{}]*}" || true)
                      oneMatch "$1" "$obj"
                      stat=$(printf '%s' "$obj" | grep -o "\"$2\":[0-9]*" | cut -d: -f2 || true)
                      oneMatch "$1.$2" "$stat"
                    }
                    # <prefix>: the arm at n = 100, 400, 1600, each answering its
                    # hand-derived value; leaves the three counts of each counter in c_<counter>_<n>.
                    sized() {
                      for n in 100 400 1600; do
                        statsRun "$1-$n"
                        [ "$val" = "$n" ] || die "$1-$n" "expected value $n, got '$val'"
                        topStat nrFunctionCalls
                        eval "c_calls_$n=$stat"
                        nestedStat sets elements
                        eval "c_sets_$n=$stat"
                        nestedStat list elements
                        eval "c_list_$n=$stat"
                      done
                    }
                    # <counter> <bound>: the counter's second difference over its first is under <bound>x.
                    # Linear growth reads 4x, quadratic 16x.
                    growsUnder() {
                      eval "a=\$c_$1_100 b=\$c_$1_400 c=\$c_$1_1600"
                      [ $((c - b)) -lt $(($2 * (b - a))) ]
                    }
                    traceCount() { # <arm> <n>: the F1 probe fired exactly n times
                      n=$(grep -c 'trace: F1-PROBE' "$TMPDIR/err" || true)
                      [ "$n" = "$2" ] || die "$1" "expected $2 F1-PROBE firing(s), saw $n"
                    }

                    # A positive control distinguishes root-only runs from a missing counter.
                    visitCount() {
                      export NIX_COUNT_CALLS=1
                      statsRun "visit-$1"
                      unset NIX_COUNT_CALLS
                      [ "$val" = "$2" ] || die "$statArm" "expected $2, got $val"
                      hits=$(jq -er --arg file "$libSrc/eval.nix" '
                        .functions | arrays |
                        [ .[] | select(.name == "resolveNode" and .file == $file) |
                          if (.count | type) == "number" and .count > 0 then .count else error("bad resolver count") end ]
                        | add // 0' "$TMPDIR/stats") || die "$statArm" "missing function counters"
                      echo "$statArm: $hits resolver calls"
                      [ "$hits" -eq "$3" ] || die "$statArm" "expected $3 resolver calls, got $hits"
                    }
                    for width in 8 16 64 256; do
                      statsRun "placed-$width"
                      [ "$val" = "$((width * (width - 1) / 2))" ] || die "$statArm" "wrong sum: $val"
                      runs=$(grep -c 'trace: placed-builder h$' "$TMPDIR/err" || true)
                      [ "$runs" = 3 ] || die "$statArm" "expected three builder runs, got $runs"
                      topStat nrThunks
                      if [ "$width" -gt 8 ]; then
                        step=$((stat - previous))
                        span=$((width - prior))
                        if [ "$width" -gt 16 ] && [ "$((step * lastSpan))" -gt "$((lastStep * span))" ]; then
                          die "$statArm" "thunks per placed child rose"
                        fi
                        lastStep=$step
                        lastSpan=$span
                      fi
                      prior=$width
                      previous=$stat
                    done
                    # Each doubling adds twice the hosts. Reject a growing per-host thunk increment.
                    for shape in plain chain; do
                      want=1
                      if [ "$shape" = chain ]; then want=false; fi
                      previous=0
                      for width in 8 16 32 64; do
                        statsRun "claims-$shape-$width"
                        [ "$val" = "$want" ] || die "$statArm" "expected $want, got $val"
                        topStat nrThunks
                        step=$((stat - previous))
                        [ "$step" -gt 0 ] || die "$statArm" "counter did not see the additional hosts"
                        if [ "$width" -gt 16 ] && [ "$step" -gt $((2 * lastStep)) ]; then
                          die "$statArm" "thunks per added host rose: $step over twice $lastStep"
                        fi
                        previous=$stat
                        lastStep=$step
                      done
                    done
                    visitCount single 11 2
                    visitCount narrow '[ "r" ]' 2
                    [ "$(grep -c 'trace: lookup c$' "$TMPDIR/err")" = 1 ] || die visit-narrow "expected one acquisition"
                    visitCount wide '[ "r" "d" "other" ]' 2
                    [ "$(grep -c 'trace: lookup c$' "$TMPDIR/err")" = 1 ] || die visit-wide "expected one acquisition"
                    visitCount parent 11 2
                    visitCount short 11 0
                    topStat nrThunks
                    short=$stat
                    visitCount long 11011 0
                    topStat nrThunks
                    [ $((stat - short)) -le 4000 ] || die visit-long "root reads added $((stat - short)) thunks, limit 4000"

                    # A27 cell 2 — the D ∖ N measurement: (D3)'s completion reaches the poisoned q and
                    # the answer becomes an anonymous uncatchable abort. Built TO FIRE.
                    diesAnonymously lrp2 "$libSrc"
                    # LATEREAD-CTL — same wiring, total late step: the walk completes and answers.
                    answers lrp2-ctl "$libSrc" 3
                    # UNDEMERR — a member the demand reaches at no level has its step applied at no level.
                    answers undemerr "$libSrc" 2

                    # The (F1) floor pair, trace arms: the clamp is floored at the walk's own seed, so
                    # the probe on shadow[f(m) − 1] never fires — on the descending arm or the monotone
                    # twin — at the same answer. The f1-within cell below is the channel's live control.
                    answers f1-trace "$libSrc" 3
                    traceCount f1-trace 0
                    answers f1-trace-ctl "$libSrc" 3
                    traceCount f1-trace-ctl 0
                    # The (F1) floor pair, div arms: the same below-f(m) coordinate poisoned — and the
                    # descending arm ANSWERS, because the floored clamp never reads it (pre-floor this
                    # arm died anonymously; the flip is the floor's engineered signature).
                    answers f1-div "$libSrc" 3
                    answers f1-div-ctl "$libSrc" 3
                    # The trace-channel positive control: the probe AT f(m) — the level-2 entry, inside
                    # the domain, demanded by the walked program itself — fires exactly once, invariant
                    # across the clamp floor: the live-channel proof beside the trace arms' counts.
                    answers f1-within "$libSrc" 3
                    traceCount f1-within 1

                    # EG-B — the outer seat's hybrid death carries the seat's name. The honest probe
                    # (the walked member is the ONLY descending instance in the universe) and the mask
                    # bound (a descending non-target beside it) both die on the div-zero channel WITH
                    # the outer-seat context naming the node (the single-node message family names the
                    # node; member attribution rests on the fixture); the ctl arms are the SAME universe refusing
                    # BY NAME at iteration 1 — z's mere membership forces nothing. The anti-masking
                    # fence is this run's own pairing: a re-masked death would surface on the THROW
                    # channel blaming a non-target and fail diesNamed's predicate, and the
                    # `diesAnonymously lrp2` cell above is the live control that the name did NOT leak
                    # into the (P2) walk channel.
                    diesNamed egb "$libSrc" n
                    evalArm egb-ctl-noz "$libSrc"
                    [ "$rc" -ne 0 ] || die egb-ctl-noz "expected a by-name refusal, got exit 0 with '$val'"
                    grep -q 'does not ascend, at iteration 1' "$TMPDIR/err" || die egb-ctl-noz "refusal is not the by-name non-ascent at iteration 1"
                    evalArm egb-ctl-plain "$libSrc"
                    [ "$rc" -ne 0 ] || die egb-ctl-plain "expected a by-name refusal, got exit 0 with '$val'"
                    grep -q 'does not ascend, at iteration 1' "$TMPDIR/err" || die egb-ctl-plain "refusal is not the by-name non-ascent at iteration 1"
                    diesNamed egb-mask "$libSrc" n

                    # hctl2 — the seed-level control. Patch a copy of lib/, assert the patch landed
                    # exactly once, and require the mis-seeded ladder to die by infinite recursion.
                    cp -r "$libSrc" lib-patched
                    chmod -R u+w lib-patched
                    if grep -q 'elemAt levelsRaw 2' lib-patched/eval.nix; then
                      die hctl2 "patch target already present"
                    fi
                    sed -z -i 's/if j == 1 then\(\s*\)builtins\.elemAt levelsRaw 1/if j == 2 then\1builtins.elemAt levelsRaw 2/' lib-patched/eval.nix
                    n=$(grep -c 'elemAt levelsRaw 2' lib-patched/eval.nix || true)
                    [ "$n" = "1" ] || die hctl2 "patch landed $n times, wanted exactly 1"
                    evalArm lrp2-ctl "$PWD/lib-patched"
                    [ "$rc" -ne 0 ] || die hctl2 "mis-seeded ladder answered '$val' — the seed level is not load-bearing"
                    grep -q 'infinite recursion' "$TMPDIR/err" || die hctl2 "death is not the infinite-recursion channel"

                    # U1-h — the `nta` cycle pays the stated price: anonymous and
                    # uncatchable in the production evaluator; refused BY NAME in the debug evaluator on
                    # the same fixture (the absence clause's live control); and the constant-keyed twin
                    # answers 1, which proves the `nta` path is reached and grows.
                    diesOnNixAbort nta-cyc "$libSrc"
                    evalArm nta-cyc-dbg "$libSrc"
                    [ "$rc" -ne 0 ] || die nta-cyc-dbg "expected a by-name refusal, got exit 0 with '$val'"
                    grep -q 'error: gen-scope: cycle detected' "$TMPDIR/err" || die nta-cyc-dbg "refusal is not the debug evaluator's named cycle"
                    answers nta-cyc-ctl "$libSrc" 1
                    # U1-i — one memo per `nta` child attribute: four reads, one application.
                    answers nta-memo "$libSrc" 1
                    traceCount nta-memo 1
                    # U2.0-c — one evaluation per node: three children, each read
                    # through the host's record with `getNta` and by identifier, in either order, at depth 1
                    # and at depth 2 (the grandchild read inside its host's own body), apply their probe 3
                    # times; the live control reads by identifier through a second evaluation, 6.
                    for c in once-d1-record once-d1-id once-d2-record once-d2-id; do
                      answers "$c" "$libSrc" 6
                      traceCount "$c" 3
                    done
                    for c in once-d1-ctl once-d2-ctl; do
                      answers "$c" "$libSrc" 6
                      traceCount "$c" 6
                    done

                    # U2.0-f — the host attribute is evaluated once however many children read it:
                    # three children read it through `getHostAt`, and it applies
                    # once — gen-scope's per-node memo, which the host's accessor reaches; the live control
                    # reads it through a second evaluation per child, 3.
                    answers hostat-once "$libSrc" 3
                    traceCount hostat-once 1
                    answers hostat-once-ctl "$libSrc" 3
                    traceCount hostat-once-ctl 3

                    # U2.0-g — enumeration and by-id resolution down a same-kind `nta` chain grow linearly in
                    # depth: doubling the depth from 6 to 12 must multiply the evaluator's
                    # function calls by less than 2.5, where linear growth reads about 1.8x and quadratic
                    # tends to 4x. A host resolved twice per level, 2^depth, read 63x (ids) and 51x (by id)
                    # at d62b595. Each value is the
                    # hand-derived answer, so a cell that stopped reaching the chain cannot pass on its count.
                    for w in ids byid; do
                      [ "$w" = ids ] && v6=7 v12=13 || v6=6 v12=12
                      callsOf "chain-$w-6"
                      [ "$val" = "$v6" ] || die "chain-$w-6" "expected value $v6, got '$val'"
                      c6=$calls
                      callsOf "chain-$w-12"
                      [ "$val" = "$v12" ] || die "chain-$w-12" "expected value $v12, got '$val'"
                      [ $((2 * calls)) -lt $((5 * c6)) ] || die "chain-$w-12" "function calls grew from $c6 at depth 6 to $calls at depth 12, not under 2.5x: enumeration is superlinear in depth"
                    done
                    # The same chain read through each host's own record, which never names an identifier:
                    # the symbol table's bytes are EQUAL at depth 6 and 12. A minted identifier contains its
                    # host's, so interning one per nested host grows the table quadratically in depth; the
                    # membership test in kindOfNode did, reading 10274 then 11207 bytes on upstream Nix at 3d7e966.
                    statsRun chain-record-6
                    [ "$val" = "6" ] || die chain-record-6 "expected value 6, got '$val'"
                    nestedStat symbols bytes
                    s6=$stat
                    statsRun chain-record-12
                    [ "$val" = "12" ] || die chain-record-12 "expected value 12, got '$val'"
                    nestedStat symbols bytes
                    echo "chain-record: symbol bytes $s6 at depth 6, $stat at depth 12"
                    [ "$stat" = "$s6" ] || die chain-record-12 "symbol bytes grew from $s6 at depth 6 to $stat at depth 12: a nested host's identifier is interned"

                    # The registry door per `eval` of one constant scope: the thunks of 400 evaluations
                    # less those of 100, over 300, is EXACTLY 64, measured on upstream Nix, Determinate and Lix alike.
                    # It read 70 before the f30ta per-evaluation cuts: the closed round state as a file constant
                    # −4, the added channels as one right operand +1, the defaulted decision bound by name −1,
                    # and the quotient test read in place −2. Earlier,
                    # re-admitting the registry on every
                    # `eval` read 166 (also what the shipped assembly reads with `lib/require-scope.nix`'s
                    # position test removed) and binding the accessor's off-path helpers, the door's refusal
                    # texts and the quotient test once each per `eval` read 95. A registry `mkRoots` admitted
                    # is decided once per registry value, never per evaluation; each value is the hand-derived n.
                    statOf registry-door-100 nrThunks
                    [ "$val" = "100" ] || die registry-door-100 "expected value 100, got '$val'"
                    d100=$stat
                    statOf registry-door-400 nrThunks
                    [ "$val" = "400" ] || die registry-door-400 "expected value 400, got '$val'"
                    [ $((stat - d100)) -eq $((64 * 300)) ] || die registry-door-400 "an eval of one constant scope costs $((stat - d100)) thunks over 300 evaluations, not exactly 64 per evaluation"

                    # U2.0-h — the `nta` channel's cost per child: the evaluator's thunks
                    # at 400 children less those at 100, over 300, is at most 36 — measured 36 on upstream Nix,
                    # Determinate and Lix alike, where c93a5c0 read 68 and the per-application attribute
                    # classification read 38. A binding paid per child that the channel does not need moves
                    # it; each value is the hand-derived 2n.
                    statOf child-cost-100 nrThunks
                    [ "$val" = "200" ] || die child-cost-100 "expected value 200, got '$val'"
                    t100=$stat
                    statOf child-cost-400 nrThunks
                    [ "$val" = "800" ] || die child-cost-400 "expected value 800, got '$val'"
                    [ $((stat - t100)) -le $((36 * 300)) ] || die child-cost-400 "the nta channel costs $((stat - t100)) thunks over 300 children, above 36 per child"
                    # The same channel when each child reads through its own record's `getNta`: the per-child
                    # accessor `child-cost` never forces. The marginal is pinned EXACTLY at 50 thunks per
                    # child, measured on upstream Nix, Determinate and Lix alike. 52 was the reading
                    # before candidate groups existed; a per-child accessor record on the read path reads 54. Any binding
                    # added to or removed from the per-child path moves it; each value is the hand-derived 2n.
                    statOf nta-read-cost-100 nrThunks
                    [ "$val" = "200" ] || die nta-read-cost-100 "expected value 200, got '$val'"
                    r100=$stat
                    statOf nta-read-cost-400 nrThunks
                    [ "$val" = "800" ] || die nta-read-cost-400 "expected value 800, got '$val'"
                    [ $((stat - r100)) -eq $((50 * 300)) ] || die nta-read-cost-400 "a child's own getNta read costs $((stat - r100)) thunks over 300 children, not exactly 50 per child"
                    # The spawn channel's walk cost per child, the same difference over an
                    # `allNodeIds` walk with one read per node: at most 139, measured 139 on upstream Nix,
                    # Determinate and Lix alike, where 4b3870f read 146 (the order's record built for every
                    # leaf's empty channels). The value is the hand-derived 2n + 2.
                    statOf walk-cost-100 nrThunks
                    [ "$val" = "202" ] || die walk-cost-100 "expected value 202, got '$val'"
                    w100=$stat
                    statOf walk-cost-400 nrThunks
                    [ "$val" = "802" ] || die walk-cost-400 "expected value 802, got '$val'"
                    [ $((stat - w100)) -le $((139 * 300)) ] || die walk-cost-400 "the walk costs $((stat - w100)) thunks over 300 children, above 139 per child"

                    # Selected-root chain and diamond materialization walk: linear in nodes on both
                    # chains (16 / 32 / 64) and diamonds (3 / 6 / 9 layers = 9 / 18 / 27 roots), and
                    # mixed-scope spawned leaf tails keep the same <= 139 thunks/child walk ceiling.
                    for n in 16 32 64; do
                      statOf "walk-chain-$n" nrThunks
                      [ "$val" = "$n" ] || die "walk-chain-$n" "expected value $n, got '$val'"
                      eval "wc$n=$stat"
                    done
                    [ $((wc64 - wc32)) -lt $((3 * (wc32 - wc16))) ] || die walk-chain-64 "selected-root chain listing grew faster than linear: $wc16 / $wc32 / $wc64"

                    for L in 3 6 9; do
                      statOf "walk-diamond-$L" nrThunks
                      [ "$val" = "$((3 * L))" ] || die "walk-diamond-$L" "expected value $((3 * L)), got '$val'"
                      eval "wd$L=$stat"
                    done
                    [ $((wd9 - wd6)) -lt $((2 * (wd6 - wd3))) ] || die walk-diamond-9 "selected-root diamond listing grew faster than linear: $wd3 / $wd6 / $wd9"

                    statOf mixed-spawn-tail-100 nrThunks
                    [ "$val" = "206" ] || die mixed-spawn-tail-100 "expected value 206, got '$val'"
                    ms100=$stat
                    statOf mixed-spawn-tail-400 nrThunks
                    [ "$val" = "806" ] || die mixed-spawn-tail-400 "expected value 806, got '$val'"
                    [ $((stat - ms100)) -le $((139 * 300)) ] || die mixed-spawn-tail-400 "mixed-scope spawned tail costs $((stat - ms100)) thunks over 300 children, above 139 per child"

                    # Single-probe invariant: a single root edge deep below grown/spawned nodes
                    # (comb, nta spine, and mixed spawned+nta spine) must stay bounded against its
                    # no-edge twin at three depths, and the nta spine must grow linearly in depth.
                    for d in 4 16 32; do
                      want=$((d * 16 + d + 2))
                      statOf "walk-spawn-comb-e0-$d" nrThunks
                      [ "$val" = "$want" ] || die "walk-spawn-comb-e0-$d" "expected value $want, got '$val'"
                      e0=$stat
                      statOf "walk-spawn-comb-e1-$d" nrThunks
                      [ "$val" = "$want" ] || die "walk-spawn-comb-e1-$d" "expected value $want, got '$val'"
                      e1=$stat
                      [ $((4 * e1)) -le $((5 * e0)) ] || die "walk-spawn-comb-e1-$d" "deep root edge comb overhead exceeded 1.25x no-edge twin: e0=$e0 e1=$e1"
                      eval "wsc_diff_$d=$((e1 - e0))"
                    done
                    [ $((wsc_diff_32 - wsc_diff_16)) -lt $((2 * (wsc_diff_16 - wsc_diff_4))) ] || die walk-spawn-comb-e1-32 "deep root edge comb delta grew faster than linear: $wsc_diff_4 / $wsc_diff_16 / $wsc_diff_32"

                    for d in 16 64 128; do
                      want=$((d + 2))
                      statOf "walk-nta-spine-e0-$d" nrThunks
                      [ "$val" = "$want" ] || die "walk-nta-spine-e0-$d" "expected value $want, got '$val'"
                      e0=$stat
                      statOf "walk-nta-spine-e1-$d" nrThunks
                      [ "$val" = "$want" ] || die "walk-nta-spine-e1-$d" "expected value $want, got '$val'"
                      e1=$stat
                      [ "$e1" -le $((2 * e0)) ] || die "walk-nta-spine-e1-$d" "nta spine overhead exceeded 2x no-edge twin: e0=$e0 e1=$e1"
                      eval "wns_e1_$d=$e1"
                    done
                    [ $((wns_e1_128 - wns_e1_64)) -lt $((2 * (wns_e1_64 - wns_e1_16))) ] || die walk-nta-spine-e1-128 "nta spine grew faster than linear: $wns_e1_16 / $wns_e1_64 / $wns_e1_128"

                    for d in 16 32 64; do
                      want=$((d + 2))
                      statOf "walk-mixed-spine-e0-$d" nrThunks
                      [ "$val" = "$want" ] || die "walk-mixed-spine-e0-$d" "expected value $want, got '$val'"
                      e0=$stat
                      statOf "walk-mixed-spine-e1-$d" nrThunks
                      [ "$val" = "$want" ] || die "walk-mixed-spine-e1-$d" "expected value $want, got '$val'"
                      e1=$stat
                      [ $((2 * e1)) -le $((3 * e0)) ] || die "walk-mixed-spine-e1-$d" "mixed spine overhead exceeded 1.5x no-edge twin: e0=$e0 e1=$e1"
                      eval "wms_diff_$d=$((e1 - e0))"
                    done
                    [ $((wms_diff_64 - wms_diff_32)) -lt $((3 * (wms_diff_32 - wms_diff_16))) ] || die walk-mixed-spine-e1-64 "mixed spine delta grew faster than linear: $wms_diff_16 / $wms_diff_32 / $wms_diff_64"

                    # A dedup group's per-key combination is linear in the group: one
                    # group of n claims, each writing its own key, at n = 100, 400, 1600. Linear growth makes
                    # the second difference in function calls 4x the first; it must stay under 5x. A per-key
                    # scan of the group read 14.7x (168840 then 2478058 calls). Calls, not thunks: the scan's
                    # predicate allocates no thunk, so the thunk count reads it as linear.
                    for n in 100 400 1600; do
                      callsOf "claim-group-$n"
                      [ "$val" = "$n" ] || die "claim-group-$n" "expected value $n, got '$val'"
                      eval "cg$n=$calls"
                    done
                    [ $((cg1600 - cg400)) -lt $((5 * (cg400 - cg100))) ] || die claim-group-1600 "function calls grow faster than linear in the group: $cg100 / $cg400 / $cg1600"

                    # The two `==`-collapsing folds are linear in their input, on EVERY counter
                    # that can see the construction they reject, each rejected construction run beside them
                    # as the live control that the counter discriminates (`tests-process-cells.nix`).
                    # mergeAttrsDeep: a fleet of n hosts under three shared keys and one shared leaf. A
                    # `foldl'` over `//` copies the accumulator per fragment: quadratic in `sets.elements`,
                    # blind in calls. `byKey`'s per-key `filter` scans every fragment per key: quadratic in
                    # calls, blind in `sets.elements`. So the fold is held under 5x on BOTH.
                    sized deep-fold
                    growsUnder sets 5 || die deep-fold "sets.elements grow faster than linear in the fleet: $c_sets_100 / $c_sets_400 / $c_sets_1600"
                    growsUnder calls 5 || die deep-fold "function calls grow faster than linear in the fleet: $c_calls_100 / $c_calls_400 / $c_calls_1600"
                    sized deep-foldl
                    growsUnder sets 5 && die deep-foldl "the control's sets.elements read linear ($c_sets_100 / $c_sets_400 / $c_sets_1600): the counter does not discriminate"
                    sized deep-filter
                    growsUnder calls 5 && die deep-filter "the control's calls read linear ($c_calls_100 / $c_calls_400 / $c_calls_1600): the counter does not discriminate"
                    # set over strings: n classes of two, through the text-keyed table, under 5x in calls; a
                    # per-kept scan of the list for twins is the control.
                    sized set-fold
                    growsUnder calls 5 || die set-fold "function calls grow faster than linear in the list: $c_calls_100 / $c_calls_400 / $c_calls_1600"
                    sized set-scan
                    growsUnder calls 5 && die set-scan "the control's calls read linear ($c_calls_100 / $c_calls_400 / $c_calls_1600): the counter does not discriminate"
                    # set over non-strings: no total key exists, so the stated cost is O(n·u), `unique`'s own
                    # class: quadratic on n classes of two, in list cells and, through the twin's lookup of
                    # its representative, in calls. Held under 17x (sub-cubic) on both, and `unique` over the
                    # same list is run as the reference the stated class is read against.
                    sized set-attrs-fold
                    growsUnder list 17 || die set-attrs-fold "list.elements grow faster than the stated n·u: $c_list_100 / $c_list_400 / $c_list_1600"
                    growsUnder calls 17 || die set-attrs-fold "function calls grow faster than the stated n·u: $c_calls_100 / $c_calls_400 / $c_calls_1600"
                    sized set-attrs-unique
                    growsUnder list 5 && die set-attrs-unique "unique's list.elements read linear ($c_list_100 / $c_list_400 / $c_list_1600): the reference is not the quadratic class"
                    # u = 1: n copies of one attrset, every one but the first a twin. Grouping the twins is
                    # linear in them: under 5x in list cells, where a twin list copied per twin read 15.5x.
                    sized set-one-fold
                    growsUnder list 5 || die set-one-fold "list.elements grow faster than linear in the twins: $c_list_100 / $c_list_400 / $c_list_1600"

                    # `same` and `mintStrata` keep every contributor's contexts (ADR-0034). `same` over n
                    # twins absorbs each once: under 5x in calls and list cells. n emitters of one node, each
                    # with its own key, collapse nothing: under 5x in calls, where a scan of every record per
                    # key (the control, run beside it) is quadratic. Set cells are not held: the content fold
                    # already copies its accumulator per new key, a term the quotient neither adds nor removes.
                    sized same-twins
                    growsUnder calls 5 || die same-twins "function calls grow faster than linear in the twins: $c_calls_100 / $c_calls_400 / $c_calls_1600"
                    growsUnder list 5 || die same-twins "list.elements grow faster than linear in the twins: $c_list_100 / $c_list_400 / $c_list_1600"
                    sized mint-disjoint
                    growsUnder calls 5 || die mint-disjoint "function calls grow faster than linear in the emitters: $c_calls_100 / $c_calls_400 / $c_calls_1600"
                    sized mint-disjoint-scan
                    growsUnder calls 5 && die mint-disjoint-scan "the control's calls read linear ($c_calls_100 / $c_calls_400 / $c_calls_1600): the counter does not discriminate"
                    # Content that contains itself is served: the quotient walks no minted value. A walk dies
                    # past `tryEval`, so the verdict is this process's exit.
                    answers mint-cyclic "$libSrc" 2
                    # A real derivation (`pkgs.hello`) is served as singleton content (top-level and nested),
                    # whereas colliding nested real FODs (alone or beside an unshared `pkgs.hello`) still abort
                    # on stack overflow rather than silently dropping a twin's store context.
                    answers mint-hello-single "$libSrc" true
                    diesOnStackOverflow mint-nested-stdenv-fod-collapse "$libSrc"
                    diesOnStackOverflow mint-hello-beside-nested-fod-collapse "$libSrc"
                    diesOnStackOverflow mint-hello-beside-bare-fod-collapse "$libSrc"
                    diesOnStackOverflow mint-hello-beside-deep-fod-collapse "$libSrc"
                    diesOnStackOverflow mint-hello-beside-string-ctx-collapse "$libSrc"

                    # Attributed bytes (envs + list + sets + values + symbols) from the last statsRun.
                    attrBytes() {
                      nestedStat envs bytes; ab=$stat
                      nestedStat list bytes; ab=$((ab + stat))
                      nestedStat sets bytes; ab=$((ab + stat))
                      nestedStat values bytes; ab=$((ab + stat))
                      nestedStat symbols bytes; ab=$((ab + stat))
                    }
                    # Colliding emitters of ONE node (E = 2, 50, 200; K = 20 common scalar keys; `.strata` read):
                    # thunks and attributed bytes grow linearly in E. Span ratio (200-50)/(50-2) = 3.125; linear
                    # holds well under 4x, where copying a shared-key list per collision grew quadratically (>15x).
                    for e in 2 50 200; do
                      statsRun "mint-shared-emitters-$e"
                      [ "$val" = "1" ] || die "mint-shared-emitters-$e" "expected value 1, got '$val'"
                      topStat nrThunks; t=$stat; eval "me_t_$e=$t"
                      attrBytes; eval "me_b_$e=$ab"
                      echo "mint-shared-emitters-$e: thunks=$t attrBytes=$ab"
                    done
                    [ $((me_t_200 - me_t_50)) -lt $((4 * (me_t_50 - me_t_2))) ] || die mint-shared-emitters-200 "thunks grow faster than linear in emitters: $me_t_2 / $me_t_50 / $me_t_200"
                    [ $((me_b_200 - me_b_50)) -lt $((4 * (me_b_50 - me_b_2))) ] || die mint-shared-emitters-200 "attributed bytes grow faster than linear in emitters: $me_b_2 / $me_b_50 / $me_b_200"

                    # Colliding keys of one node (E = 2 emitters, 10 nodes; K = 50, 200, 400 common scalar keys;
                    # `.strata` read): thunks and attributed bytes grow linearly in K. Span ratio (400-200)/(200-50)
                    # = 1.333; linear holds well under 2x (quadratic list/set copying reads 2.30x).
                    for k in 50 200 400; do
                      statsRun "mint-shared-keys-$k"
                      [ "$val" = "1" ] || die "mint-shared-keys-$k" "expected value 1, got '$val'"
                      topStat nrThunks; t=$stat; eval "mk_t_$k=$t"
                      attrBytes; eval "mk_b_$k=$ab"
                      echo "mint-shared-keys-$k: thunks=$t attrBytes=$ab"
                    done
                    [ $((mk_t_400 - mk_t_200)) -lt $((2 * (mk_t_200 - mk_t_50))) ] || die mint-shared-keys-400 "thunks grow faster than linear in keys: $mk_t_50 / $mk_t_200 / $mk_t_400"
                    [ $((mk_b_400 - mk_b_200)) -lt $((2 * (mk_b_200 - mk_b_50))) ] || die mint-shared-keys-400 "attributed bytes grow faster than linear in keys: $mk_b_50 / $mk_b_200 / $mk_b_400"

                    # `inheritSet { }` on a plain string followed by an equal twin carrying an unbuilt flake
                    # source's context (`self` never copied to the store): must serve and preserve the context
                    # without aborting past `tryEval` on Nix and Determinate. Each cell writes fresh random
                    # bytes to a tracked file in a temporary git flake so the store path is unbuilt every run.
                    unbuiltDir="$TMPDIR/inheritset-unbuilt"
                    mkdir -p "$unbuiltDir" "$TMPDIR/unbuilt-home" "$TMPDIR/unbuilt-cache"
                    {
                      printf '{\n  outputs = { self }:\n    let\n'
                      printf '      prelude = import "%s/lib";\n' "$genPreludeSrc"
                      printf '      graph = import "%s" { inherit prelude; };\n' "$genGraphSrc"
                      printf '      algebra = import "%s/lib";\n' "$genAlgebraSrc"
                      printf '      identity = import "%s/lib";\n' "$genIdentitySrc"
                      printf '      gs = import "%s/default.nix" { inherit prelude graph identity algebra; };\n' "$libSrc"
                      cat <<'NIX'
                tok = builtins.substring 0 0 "''${self}" + "a";
                scope = gs.mkRoots {
                  parentGraph = gs.graph.node "a";
                  importGraph = gs.graph.empty;
                  decls.a.tags = [ "a" tok ];
                  kindById = { };
                };
                ev = gs.eval { } {
                  imports = _: _: [ ];
                  children = _: _: { };
                  marks = _: _: [ ];
                  tags = gs.inheritSet { } (n: n.decls.tags or null);
                } scope;
                got = ev.get "a" "tags";
              in
              {
                elem = builtins.elem "a" got;
                val = got;
                ctx = builtins.length (builtins.attrNames (builtins.getContext (builtins.head got)));
                tryeval = (builtins.tryEval (builtins.head got)).success;
              };
          }
          NIX
                    } > "$unbuiltDir/flake.nix"
                    git -C "$unbuiltDir" -c init.defaultBranch=main init -q .
                    printf 'init\n' > "$unbuiltDir/nonce"
                    git -C "$unbuiltDir" add -A
                    evalUnbuilt() {
                      local arm="$1" want="$2" salt rc=0 uval
                      salt=$(od -An -tx1 -N 16 /dev/urandom | tr -d ' \n')
                      printf '%s-%s-%s\n' "$arm" "$ran" "$salt" > "$unbuiltDir/nonce"
                      uval=$(env -u NIX_STATE_DIR -u NIX_LOG_DIR HOME="$TMPDIR/unbuilt-home" XDG_CACHE_HOME="$TMPDIR/unbuilt-cache" \
                        nix --extra-experimental-features 'nix-command flakes' eval --impure --json "$unbuiltDir#$arm" 2>"$TMPDIR/err") || rc=$?
                      ran=$((ran + 1))
                      [ "$rc" -eq 0 ] || die "inheritset-unbuilt-$arm" "expected exit 0, got rc=$rc: $(tail -n 5 "$TMPDIR/err")"
                      uval=$(printf '%s\n' "$uval" | tail -n 1)
                      [ "$uval" = "$want" ] || die "inheritset-unbuilt-$arm" "expected $want, got '$uval'"
                    }
                    evalUnbuilt elem 'true'
                    evalUnbuilt val '["a"]'
                    evalUnbuilt ctx '1'
                    evalUnbuilt tryeval 'true'

                    # Recursive two-derived-literals least-model thunk scaling (64 -> 256).
                    # With the one-watch semi-naive index, thunks scale linearly (~3.9x across 4x n);
                    # without the index, rule re-scans scale quadratically (~14.5x).
                    statsRun "two-derived-literals-64"
                    [ "$val" = "127" ] || die "two-derived-literals-64" "expected 127, got '$val'"
                    topStat nrThunks; tdl_64=$stat
                    statsRun "two-derived-literals-256"
                    [ "$val" = "511" ] || die "two-derived-literals-256" "expected 511, got '$val'"
                    topStat nrThunks; tdl_256=$stat
                    echo "two-derived-literals: 64=$tdl_64 256=$tdl_256"
                    [ "$tdl_256" -lt $((6 * tdl_64)) ] || die "two-derived-literals-256" "thunks grew superlinearly (index missing?): 64=$tdl_64 256=$tdl_256"

                    # Late-derived shared watch (10,000 rules re-watching on one late atom `w`):
                    # without forcing updated `dynWatches` list spines each round, `w` accumulates
                    # 10,000 nested `++` thunks and aborts on max-call-depth when `w` is derived.
                    statsRun "shared-watch-chain-10000"
                    [ "$val" = "20002" ] || die "shared-watch-chain-10000" "expected 20002, got '$val'"

                    # Four 16-rule conjunctive families pinned under the round-8 one-watch switch.
                    statsRun "mostly-facts-16"
                    [ "$val" = "16" ] || die "mostly-facts-16" "expected 16, got '$val'"
                    statsRun "all-in-one-round-16"
                    [ "$val" = "18" ] || die "all-in-one-round-16" "expected 18, got '$val'"
                    statsRun "four-lit-wait-16"
                    [ "$val" = "20" ] || die "four-lit-wait-16" "expected 20, got '$val'"
                    statsRun "deep-chain-16"
                    [ "$val" = "17" ] || die "deep-chain-16" "expected 17, got '$val'"

                    # 0/0 is a false pass: the runner must have executed every cell above.
                    [ "$ran" = "143" ] || die runner "expected 143 evaluations, ran $ran"
                    echo "tests-process: 143 cells, every exit read unpiped, every death on its named channel; nta-cyc channel: $(cat "$TMPDIR/channel-nta-cyc")" > $out
        ''
        + ''
          cat "$out"
        ''
      );
    };
}
