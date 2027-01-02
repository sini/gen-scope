# THE STANDALONE ENTRY, EXERCISED. The root `default.nix` is the non-flake path `AGENTS.md`
# documents, and every OTHER cell in this suite takes `genScope` from `ci/flake.nix`, which builds it
# with `import ../lib` from ci's own inputs and so never evaluates the root shim. This is the cell
# that does — the L1 migration replaced this file's PREDECESSOR (the pre-arm-B shape) with the
# resolver-seam shape below: three dependencies, wired the same three-channel way every other library
# in this roster now is.
#
# ★ THIS FILE'S FORMALS ARE `genPreludeLib`, `genGraph`, `genIdentity` — NOT bare
# `prelude`/`graph`/`identity`. `ci/flake.nix`'s `specialArgs` supplies them under those
# names (`genPreludeLib = prelude;` beside each sibling's own `gen`-prefixed name), the harness's own
# naming, which diverges from every other member of this migration's batch: gen-bind and
# gen-dispatch supply bare `prelude`, gen-graph supplies `genPrelude`, and this library alone
# supplies `genPreludeLib` and names the other two siblings directly rather than through one shared
# instance. The SHIM's own dependency formals stay `prelude`, `graph`, `identity`; `entryArgs` below
# is the one place the harness names and the shim names meet.
#
# ★★ THE CELL IS PURE, AND THE PURITY IS A CONSEQUENCE OF HOW IT IS CALLED. The shim's three
# dependency defaults each `builtins.fetchTarball` the flake-locked revision; supplying every one
# explicitly means none of those defaults is ever forced, so this reaches the network not at all.
# What it tests is the shim's SIGNATURE and its DELEGATION — which is precisely where the defect
# lives. The bare `import ../.. { }` form does NOT have this property, and the difference is measured
# rather than assumed: with the shim's `src` formal replaced by a `throw`, the bare form aborts —
# reported at the `prelude` key — while the supplied form evaluates clean with that same `throw`
# installed.
#
# ONE KEY PER SIBLING THIS SHIM CONSTRUCTS, AND EACH IS A DRIVEN CALL RATHER THAN AN ECHO:
#   prelude  — `mkProgram`'s atom fold runs through `prelude.listToAttrs`/`prelude.genList` over the
#              rule list, so forcing its result is what drives the call through gen-prelude rather
#              than merely returning the caller-supplied rules unread.
#   graph    — `engine.solve`'s condensation runs through `graph.condensation` over the program's
#              dependency accessor, so forcing `.condensationDepth` is what drives the call through
#              gen-graph rather than merely returning the program unexamined.
#   identity — `mint.mintStrata`'s per-record mint runs through `hashIdentity` (destructured out of
#              `identity` by `lib/default.nix` and threaded into `mint.nix`), so forcing a minted
#              node's `.identity` is what drives the call through gen-identity rather than merely
#              echoing the caller-supplied record back.
#
# ★★ THE KEYS ABOVE ARE THE SEMANTIC HALF AND THEY DO NOT CARRY THE WIRING ON THEIR OWN: a driven
# call can only observe a dependency the library actually READS. What holds the wired SET itself are
# the three structural/totality cells below
# (`test-every-wired-dependency-defaults-to-its-own-node`,
# `test-the-wired-dependency-set-is-the-libs-own-formals`,
# `test-the-defaulted-entry-forces-every-dependency`), each total over every wired dependency BY
# CONSTRUCTION and so loud on a silent addition or drop precisely because it asks nothing about
# whether `lib/` reads the thing.
{
  genScope,
  genPreludeLib,
  genGraph,
  genIdentity,
  genAlgebra,
  lib,
  lockedRepo,
  ...
}:
let
  # ★ ONE binding, read by BOTH cells. Duplicating the literal makes the control guard its own copy
  # and nothing else — measured: main copy broken ⇒ 2/2 exit 0 on a tree carrying a real member.
  needle = ''}/lib"[[:space:]]*\{'';

  # The same construction `ci/tests/purity.nix` uses, over the same file, for the same stated reason.
  stripComments =
    text:
    lib.concatStringsSep "\n" (
      map (line: lib.head (lib.splitString "#" line)) (lib.splitString "\n" text)
    );

  # ★ THE THREE dependency formals, from the SAME bindings `ci/flake.nix` builds its `lib` output
  # from. That is what keeps this cell offline, and it is also what makes the cell a reading of the
  # SHIM: over two different substrate builds it would be exercising two libraries.
  # ★★ THE ARGUMENT SET IS BOUND ONCE, AND BOTH THE APPLICATION AND THE TOTALITY CELL READ THIS
  # BINDING — `needle`'s rule above, carried to the argument set. Two literals spelled the same are
  # TWO PREDICATES, and the totality cell would then be comparing the shim against a copy nothing
  # applies.
  entryArgs = {
    prelude = genPreludeLib;
    graph = genGraph;
    identity = genIdentity;
    algebra = genAlgebra;
    # The shim's own plumbing, which this cell is now obliged to CHOOSE rather than inherit. The
    # `throw` is what makes non-hermeticity IMPOSSIBLE for this application rather than merely
    # detected — but it is NOT the guard: a shim carrying `...` would swallow these keys unread and
    # unreported. The guard is the pair of cells below.
    #
    # ★ THE SEAM IS `src`, AND IT IS PATH-SHAPED. The shim reads its own `ci/flake.lock` as local
    # DATA, so there is no `lock` formal left to neutralise and a cell passing one neither needed to
    # nor could; what remains injectable is the single expression that fetches. `dep` is the
    # arity-dispatching resolver built over it and is closed for the same reason — a formal left at
    # its default is a channel this application did not choose.
    #
    # ★ `wire` IS THE THIRD SEAM AND IT IS CHOSEN, NOT CLOSED. It is the shim's own wiring of
    # `./lib`, restated here because the totality rule below admits no formal left at its default —
    # closing it with a `throw` would leave this application with nothing to exercise. The hermetic
    # cells at the foot of this file are where it is INJECTED rather than reproduced.
    inputs = { };
    src = segs: throw "the entry cell must not fetch: ${builtins.concatStringsSep "." segs}";
    dep = segs: throw "the entry cell must not build: ${builtins.concatStringsSep "." segs}";
    wire =
      {
        deps,
        fetch,
        lock,
      }:
      import ../../lib deps;
  };

  entry = import ../.. entryArgs;

  # ★★ THE SEAM-CLOSING ARGUMENT SET FOR THE HERMETIC PAIR AT THE FOOT OF THIS FILE, BOUND RATHER
  # THAN WRITTEN AT THE APPLICATION — `entryArgs`' own rule, for the same reason. `dep` stops the
  # resolver at the PATH instead of fetching it, and replacing `wire` publishes the whole record the
  # shim's body hands TO `wire` — its `deps` half is the attrset `./lib` receives only while `wire`'s
  # own default is `{ deps, fetch, lock }: import ./lib deps`, which the cell at the foot of this file is
  # what holds, and its `fetch` half carries the shim's own `follows` rule, which is why nothing below
  # transcribes that rule. So this application is hermetic by CONSTRUCTION. Nothing else is supplied:
  # every dependency formal is left at its default, which is the point — the defaults are the
  # subject.
  pathArgs = {
    dep = segs: segs;
    wire = args: args;
  };
  seam = import ../.. pathArgs;
  paths = seam.deps;

  # ★★★ THE SHIM'S OWN RESOLVER, READ RATHER THAN RETRANSCRIBED. `default.nix` holds the ONE
  # declaration of the `follows` rule in this library and publishes it in the record its body hands
  # to `wire`; this is that binding and not a copy of it. So the fixture control below drives the
  # expression the shim itself resolves with, and `…-defaults-to-its-own-node` resolves the shim's
  # declared paths by the shim's own rule rather than by a second copy that can agree with its own
  # expectation while both are wrong.
  shimResolve = seam.fetch.resolve;

  # ★ THE ROOT LOCK, READ AS PURE DATA — and the rule that walks it is NOT TRANSCRIBED HERE:
  # `shimResolve` above IS `default.nix`'s binding. A direct edge IS the node key; a `follows` value
  # is a PATH resolved segment by segment from this lock's own root. Never `lock.nodes.<label>` — a
  # last-segment shortcut reads a DIFFERENT node, and this library's OWN `ci/flake.lock` is a live
  # instance of exactly that: its `gen-prelude` root input resolves to a different node under the
  # walked rule than the bare label `gen-prelude` names. Reading the lock is pure data; nothing here
  # fetches.
  lock = seam.lock;

  # ★★ THE RESOLVER IS BOUND OVER ITS LOCK, AND THAT IS WHAT MAKES ITS CONTROL EXPRESSIBLE AT ALL. A
  # `repoOf` closed over THIS lock has no free parameter, so a control could only re-assert the main
  # arm's own value; taking the lock as an argument is what puts the control AT AN INPUT THE MAIN ARM
  # DOES NOT USE. `shimResolve` takes its lock the same way and for the same reason — which is why
  # `default.nix` publishes the LOCK-PARAMETERISED rule rather than its own applied `fetch`. The
  # `lock` formal here deliberately shadows the binding above.
  #
  # ★★★ AND THE CONTROL IS NOT CEREMONY, IT IS THE ENTIRE ORACLE FOR THIS RULE — which this library
  # declares EXACTLY ONCE, in `default.nix`, so *this rule* now names one expression and not two. A
  # hermetic fixture is the only thing that can discriminate the resolver rule where `repoOf`'s
  # `.locked.repo` reading cannot — and MEASURED, this is that library: `default.nix`'s own comment
  # records that the walked path and the last-segment shortcut resolve `gen-prelude` to different
  # NODES at this library's real `ci/flake.lock`, but both nodes are `gen-prelude` revisions, so
  # `repoOf lock ["gen-prelude"]` reads `"gen-prelude"` under EITHER rule — a RED-drive on the real
  # resolver (corrupted to the last-segment shortcut) left `test-every-wired-dependency-…` GREEN and
  # only this fixture cell went RED, in the same run. The fixture below is transcribed verbatim
  # regardless, because the rule this suite protects is declared once and the same hermetic
  # construction is what makes it total over every member of the roster — here it is the ONLY member
  # of the pair that can discriminate the rule at all, elsewhere it is the one that generalizes past
  # whatever the real lock happens to agree on today.
  #
  # ★ THE REPOSITORY OF A NODE IS READ BY gen-harness `lockedRepo` (`lock-node.nix`), the one home of
  # the rule `ci-self-input.nix`'s scanner states. A node naming no repository reads `null`, which the
  # cell reports as a mismatch rather than throwing.
  repoOf = lock: segs: lockedRepo lock.nodes.${shimResolve lock segs}.locked;

  # ★ THE FIXTURE LOCK, AND IT IS TWO CLAIMS IN ONE SHAPE. `root → a` is a DIRECT edge, where the
  # value IS the node key; `a-node → b` is a `follows` PATH resolved from the lock's own root — so
  # both branches of `following` are exercised. Walking `[ "a" "b" ]` lands on `the-walked-node`;
  # indexing the last segment lands on the unrelated node keyed `b`. The two rules disagree BY
  # CONSTRUCTION, which is what makes the control total over every library rather than over the ones
  # whose own lock happens to disagree. It is a literal: nothing here reads a file or fetches.
  followsFixture = {
    root = "root";
    nodes = {
      root.inputs = {
        a = "a-node";
        elsewhere = "the-walked-node";
      };
      a-node.inputs.b = [ "elsewhere" ];
      the-walked-node.locked.repo = "gen-walked";
      b.locked.repo = "gen-indexed";
    };
  };

  # ★★ THE SHIM'S `wire` DEFAULT, COUNTED AS TEXT. `[[:space:]]` spans the newline a formatter may
  # put anywhere inside the default, and COMMENTS ARE STRIPPED FIRST — load-bearing here rather than
  # prophylactic, because the shim's own prose quotes this default, so an unstripped scan keeps
  # reading 1 on a file whose CODE has been rewired. Bound once and read by BOTH cells below: two
  # literals spelled the same are two predicates, and the control would then guard only its own copy.
  wireNeedle = ''wire[[:space:]]*\?[[:space:]]*[{][[:space:]]*deps[[:space:]]*,[[:space:]]*fetch[[:space:]]*,[[:space:]]*lock[[:space:]]*,?[[:space:]]*[}][[:space:]]*:[[:space:]]*import[[:space:]]+\./lib[[:space:]]+deps[[:space:]]*,'';
  countWire =
    text:
    builtins.length (
      builtins.filter builtins.isList (
        builtins.split wireNeedle (
          builtins.concatStringsSep "" (builtins.filter builtins.isString (builtins.split "#[^\n]*" text))
        )
      )
    );

  # ★★ THE READER IS BOUND, NOT ITS READING, AND THAT IS THE FIRST CONJUNCT OF THE ARMING RULE
  # RATHER THAN THE WHOLE OF IT. A bound READING (`shimFormals = builtins.attrNames
  # (builtins.functionArgs (import ../..))`) has no free parameter, so its control has nowhere else
  # to exercise it and can only re-assert the main arm's own value: MEASURED, that shape reads
  # `10/10 successful, exit 0` under the very tamper it exists to catch. Binding the READER is what
  # makes the control's DIFFERENT INPUT expressible at all.
  formalsOf = f: builtins.attrNames (builtins.functionArgs f);

  # ★ THE SECOND NEEDLE, bound once and read by both arms below for the same reason `needle` is.
  # `[[:space:]]*` spans the newline a formatter may put between `../..` and `{`. It does not match
  # `formalsOf (import ../..)` (a `)` follows, not a `{`) nor a path one segment longer (a `/`
  # follows), so the one thing it counts is an entry application to a literal.
  entryNeedle = ''\.\./\.\.[[:space:]]*\{'';
  countEntry =
    text: builtins.length (builtins.filter builtins.isList (builtins.split entryNeedle text));

  # ★ THE THIRD NEEDLE, AND IT SCANS THE COMPLEMENT OF THE ONE PERMITTED SHAPE, never the defect's
  # spelling: every binding of `lock` is captured, and any right-hand side other than `seam.lock` is
  # offending — so a path bound a statement earlier, an aliased `readFile` and a read moved into a
  # second file red exactly as the 2026-09-16 reversion does. The leading class keeps `lockPath =`
  # and `seedlock =` out, `[^=;]` keeps `lock ==` out, and `seamBound` counts the permitted shape
  # itself, so a binding moved into an `inherit`, which no `lock =` scan can see, reds on its
  # absence. COMMENTS ARE STRIPPED FIRST, for the reason `wireNeedle`'s scan strips them.
  lockBindingNeedle = "(^|[^[:alnum:]_'-])lock[[:space:]]*=([^=;][^;]*);";
  lockBindingsOf =
    text:
    let
      rhss = map (m: builtins.elemAt m 1) (
        builtins.filter builtins.isList (
          builtins.split lockBindingNeedle (
            builtins.concatStringsSep "" (builtins.filter builtins.isString (builtins.split "#[^\n]*" text))
          )
        )
      );
      isSeam = rhs: builtins.match "[[:space:]]*seam[.]lock[[:space:]]*" rhs != null;
    in
    {
      offending = builtins.length (builtins.filter (rhs: !isSeam rhs) rhss);
      seamBound = builtins.length (builtins.filter isSeam rhss);
    };
  # ★★★ THE FIXED-OUTPUT FETCH RULE, COUNTED AS TEXT. `default.nix`'s `fetch` binding is the one place
  # this library fetches, and Nix publishes no default, so the reading that `src` takes that rule is
  # textual, as `countWire`'s is. COMMENTS ARE STRIPPED, then EVERY whitespace character is deleted, so
  # a formatter's line breaking cannot move the reading. Bound once and read by both cells below.
  fetchRule = ''
    fetch = {
      inherit resolve;
      node = resolve lock;
      locked =
        locked:
        if builtins.attrNames locked == [ "lastModified" "narHash" "owner" "repo" "rev" "type" ] && locked.type == "github" then
          let tarball = builtins.fetchTarball { url = "https://github.com/''${locked.owner}/''${locked.repo}/archive/''${locked.rev}.tar.gz"; sha256 = locked.narHash; }; in
          builtins.seq (builtins.path { name = "source"; sha256 = locked.narHash; path = tarball; }) tarball
        else
          throw "gen-scope: a locked node of type `''${toString (locked.type or null)}` with attributes ''${toString (builtins.attrNames locked)} has no fixed-output form here; refusing rather than falling back to fetchTree";
    };
  '';
  # The comment marker, spelled as a JSON escape so that no `#` stands inside a string literal on any
  # line here: a line-wise comment strip cuts at the first `#` and would truncate live code there.
  commentMarker = builtins.fromJSON ''"\u0023"'';
  fetchSrcLine = "src ? segs: fetch.locked lock.nodes.\${fetch.node segs}.locked,";
  countFetch =
    text:
    let
      dense =
        s:
        builtins.replaceStrings [ " " "\n" "\t" ] [ "" "" "" ] (
          builtins.concatStringsSep "\n" (
            map (l: builtins.head (builtins.split commentMarker l)) (
              builtins.filter builtins.isString (builtins.split "\n" s)
            )
          )
        );
      occurrences =
        needle: hay:
        (builtins.stringLength hay - builtins.stringLength (builtins.replaceStrings [ needle ] [ "" ] hay))
        / builtins.stringLength needle;
      d = dense text;
    in
    {
      fetchTree = occurrences "builtins.fetchTree" d;
      rule = occurrences (dense fetchRule) d;
      src = occurrences (dense fetchSrcLine) d;
    };

  # ★ ONE REAL SIX-KEY `github` NODE, so that in C3's `extraKey` arm the added `host` key is the ONLY
  # difference from an admitted node: a fixture missing `lastModified` lets a rule that ignores `host`
  # pass. The arm is not named for the key, which is no word of this library's vocabulary (ADR-0035).
  githubNode = {
    lastModified = 0;
    narHash = "sha256-AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=";
    owner = "sini";
    repo = "gen-prelude";
    rev = "0000000000000000000000000000000000000000";
    type = "github";
  };
  refusesFetch =
    locked: !(builtins.tryEval (builtins.deepSeq (seam.fetch.locked locked) true)).success;
in
{
  flake.tests.entry.test-standalone-entry-constructs-its-siblings =
    let
      chain = entry.mkProgram [
        { head = "a0"; }
        {
          head = "a1";
          pos = [ "a0" ];
        }
      ];
      minted =
        entry.mintStrata
          {
            widget = { };
          }
          [
            {
              pass = 0;
              identifier = "a";
              kind = "widget";
              relata = { };
              content = { };
              site = "s";
            }
          ];
    in
    {
      expr = {
        prelude = (entry.mkProgram [ { head = "a"; } ]).atoms;
        graph = (entry.solve [ ] chain).condensationDepth;
        # ★ THE PREFIX, NOT `isString` — a corrupted `hashIdentity` returning a constant string of
        # the wrong shape (e.g. `""`) would still satisfy `isString`. `mint.nix`'s own IDENTITY
        # vocabulary states the output shape as `"<kind>:" + digest`; the prefix is what a caller
        # of gen-identity's authority actually observes and is what a corruption there disturbs.
        identity = builtins.substring 0 7 minted.nodes.a.identity;
      };
      expected = {
        prelude = [ "a" ];
        graph = 1;
        identity = "widget:";
      };
    };

  # ★ THE CELL ABOVE CANNOT SEE THIS CLASS, and the reason is the property that makes it hermetic: it
  # supplies every dependency formal explicitly, so the shim's `fetch`-backed DEFAULTS — which is
  # where the divergence lives — are never forced. Forcing them would put `builtins.fetchTarball` inside
  # the suite. This cell reads the CONSTRUCTION instead of the outcome, which is strictly wider: it
  # also catches the member that never throws (a defaulted formal on the far side turns the loud arm
  # of the class silent) and the member that has not yet drifted.
  #
  # ★★ COMMENTS ARE STRIPPED FIRST, AND THAT IS LOAD-BEARING RATHER THAN TIDY. `ci/tests/purity.nix`
  # states the same property for the same reason and over this same file: the house convention for a
  # FIXED member is a comment explaining why not `/lib`, and a raw scan reds on that comment while
  # the file is correct. The strip is PROPHYLACTIC — it stops the next correctly-written comment from
  # reddening a correct file.
  #
  # ★ `[[:space:]]*` spans the newline a formatter may put between `/lib"` and `{` — measured: a
  # line-anchored form misses exactly that.
  #
  # ★★ THE NEEDLE IS BOUND ONCE AND BOTH CELLS READ THAT BINDING. Two literals spelled the same are
  # TWO PREDICATES, and the control would then guard only its own copy.
  flake.tests.entry.test-no-dependency-is-built-past-its-own-entry =
    let
      parts = builtins.split needle (stripComments (builtins.readFile ../../default.nix));
    in
    {
      expr = {
        count = builtins.length (builtins.filter builtins.isList parts);
        reaches = map builtins.head (
          builtins.filter (m: m != null) (
            map (p: builtins.match ''.*"(gen-[a-z-]+)"[[:space:]]*]$'' p) (
              builtins.filter builtins.isString parts
            )
          )
        );
      };
      expected = {
        count = 0;
        reaches = [ ];
      };
    };

  # ★★ THE DETECTOR IS SHOWN ABLE TO FIRE, IN THE SAME RUN, ON THE SAME PREDICATE. Without it,
  # `count = 0` is equally consistent with a needle that cannot match.
  flake.tests.entry.test-control-the-entry-shape-check-discriminates = {
    expr = builtins.length (
      builtins.filter builtins.isList (
        builtins.split needle (stripComments ''
          {
            graph ? import "''${fetch "gen-graph"}/lib"
              { inherit prelude; },
          }: null
        '')
      )
    );
    expected = 1;
  };

  # ★★★ THE HERMETICITY OF THIS CELL BECOMES AN INVARIANT HERE, AND IT TAKES TWO CELLS BECAUSE THEY
  # ANSWER DIFFERENT QUESTIONS. Everything above is offline only because the argument set happens to
  # supply every `fetch`-backed formal, and that was a property of the file's TEXT which nothing
  # asserted. The broken state would look exactly like the correct one without an invariant rather
  # than one more reading of it.
  #
  # ★★ THE OBLIGATION IS TOTAL — every formal the shim DECLARES. "Harmless" is not a property of a
  # formal but of its DEFAULT EXPRESSION, which changes without notice.
  #
  # ★ IT IS HERMETIC, MEASURED: `builtins.functionArgs` does not force defaults. Reading a signature
  # never reaches the network.
  #
  # ★ EQUALITY, NOT CONTAINMENT: a key the shim does not declare would be accepted, unread and
  # unreported under `...`, so containment would pass a stale key forever. Equality reds on it,
  # loudly, naming it.
  flake.tests.entry.test-the-entry-application-is-total = {
    expr = formalsOf (import ../..);
    expected = builtins.attrNames entryArgs;
  };

  # ★★★ AN ARMED PAIR IS A CONJUNCTION: the two arms SHARE the operand (`formalsOf`), AND the control
  # exercises that operand AT AN INPUT THE MAIN ARM DOES NOT USE. Either half alone detects nothing.
  #
  # ★ THE FIXTURE NAMES `a` AND `b`, which are the formals of a lambda THIS CELL WRITES and no shim
  # supplies. That is the different input, not an exception to "no formal OF THE SHIM is hardcoded":
  # a control written to avoid every literal name would have to reach for the shim's own formals,
  # which puts it at the main arm's input and makes it blind.
  flake.tests.entry.test-control-the-formals-reader-discriminates = {
    expr = formalsOf (
      {
        a,
        b ? null,
      }:
      null
    );
    expected = [
      "a"
      "b"
    ];
  };

  # ★★ THE STRUCTURAL CELL — the one the semantic instrument above cannot replace, because the edit
  # that reintroduces the defect is the same edit that removes the semantic instrument. It reads THIS
  # file's own text and refuses the bare application outright, so the property survives tomorrow's
  # edit instead of describing today's.
  #
  # ★★ COMMENTS ARE STRIPPED FIRST, AND ACROSS THIS DOMAIN THAT IS LIVE RATHER THAN PROPHYLACTIC.
  flake.tests.entry.test-the-entry-is-never-applied-to-a-literal = {
    expr = countEntry (stripComments (builtins.readFile ./entry.nix));
    expected = 0;
  };

  # ★★ THE FIXTURE IS ASSEMBLED, AND THAT IS THE MECHANISM RATHER THAN A FLOURISH. The cell above
  # reads THIS FILE, unlike `needle`'s cell which reads the shim — so a fixture written as a plain
  # literal would appear in the very text the main arm scans and red it.
  flake.tests.entry.test-control-the-literal-application-check-discriminates = {
    expr = countEntry ("  entry = import ../" + ".. { };");
    expected = 1;
  };

  # ★★★ THE DEFAULT ITSELF — the cell this suite is otherwise blind to by the property that makes the
  # cells above hermetic. `entry` supplies every dependency formal, so the shim's `ci/flake.lock`-backed
  # defaults never fire there; nothing is supplied here.
  #
  # ★★ THE CALL IS ARITY-DISPATCHED, NOT `import ../.. { }`. A dependency-free library publishes its
  # root as a bare VALUE rather than a function, so the literal application is wrong at those roots by
  # design; the dispatch below is the one form total over the roster, and it is the same construct the
  # shim's own `dep` uses. ★ It also keeps the structural cell above honest: the dispatch reads
  # `import ../..` UNAPPLIED, which the literal-application needle does not count.
  flake.tests.entry.test-the-defaulted-entry-publishes-the-flake-surface =
    let
      root = import ../..;
      dispatched = if builtins.isFunction root then root { } else root;
    in
    {
      expr = builtins.attrNames dispatched;
      expected = builtins.attrNames genScope;
    };

  # ★★ EVERY WIRED DEPENDENCY RESOLVES, AND RESOLVES TO A NODE OF ITS OWN REPOSITORY. The shim states
  # its intent as a PATH; this resolves that path through the same lock by the same rule and asks
  # which repository the node it lands on belongs to. A path repointed at a live-but-wrong dependency
  # reds here, naming the formal and the repository it reached. It is HERMETIC: `pathArgs` closes
  # `dep`, so the map is read and resolved without a fetch.
  #
  # ★ STATED CEILING: `locked.repo` is neither `owner` nor node identity. A same-named repository
  # under another owner passes, and so does a path repointed at a DIFFERENT NODE of the right
  # repository. Recorded open rather than repaired.
  flake.tests.entry.test-every-wired-dependency-defaults-to-its-own-node = {
    expr = builtins.mapAttrs (_: repoOf lock) paths;
    expected = builtins.mapAttrs (formal: _: "gen-" + formal) paths;
  };

  # ★★★ THE DISCRIMINATING HALF OF THE CELL ABOVE — and for the `follows` rule it is the whole
  # oracle, not a supplement to one, because the rule has ONE declaration and `repoOf` is built over
  # it. The two arms SHARE `repoOf`, hence share `shimResolve`, hence share `default.nix`'s own fold;
  # this one exercises it AT AN INPUT THE MAIN ARM DOES NOT USE — a hand-written lock whose path walk
  # and whose last-segment shortcut land on different nodes by construction. Transcribed verbatim
  # rather than simplified, and MEASURED rather than assumed: with the resolver corrupted in place to
  # the last-segment shortcut, `repoOf lock ["gen-prelude"]` (the cell above) stayed GREEN — the
  # shortcut node and the walked node are both real `gen-prelude` revisions, so `locked.repo` reads
  # "gen-prelude" either way, and the cell above cannot see a same-repo different-revision divergence
  # by construction (its own stated ceiling) — while this fixture cell, whose two candidate nodes
  # carry DIFFERENT repo names, went RED on the same corruption in the same run. So at THIS library
  # the fixture is not redundant with the cell above, it is the ONLY one of the two that discriminates
  # the resolver rule at all; a second RED-drive repointing the `prelude` FORMAL itself at the wrong
  # dependency (`dep ["gen-graph"]`) confirmed the cell above does its own, different job — catching a
  # formal wired to the wrong sibling entirely — which the fixture cell does not cover.
  flake.tests.entry.test-control-the-follows-resolver-discriminates = {
    expr = repoOf followsFixture [
      "a"
      "b"
    ];
    expected = "gen-walked";
  };

  # ★★ THE DENOMINATOR, TAKEN INDEPENDENTLY — without it the cell above is vacuous over an empty map.
  # `paths` is what the root WIRES; `functionArgs (import ../../lib)` is what the library REQUIRES,
  # read from a different file by a different builtin. A dependency dropped from the shim's body reds
  # here even though every surviving path still resolves.
  flake.tests.entry.test-the-wired-dependency-set-is-the-libs-own-formals = {
    expr = builtins.attrNames paths;
    expected = builtins.attrNames (builtins.functionArgs (import ../../lib));
  };

  # ★★★ THE DEFAULT FORCED — the one cell in this file that is NOT hermetic. Forcing it IS
  # `builtins.fetchTarball`: the accepted price of measuring the non-flake contract at all, and it
  # remains PURE, because `fetchTarball` on a locked node is narHash-addressed with no channel and no
  # `<…>`. `builtins.seq` of the dispatched root runs the shim's eager body, which forces every wired
  # dependency to WHNF before `./lib` sees it, so a nonexistent node, an unresolvable follows path or
  # a throwing root is loud at the BOUNDARY rather than wherever a consumer first happens to reach it.
  #
  # ★ THE FORCE STOPS AT WHNF, DELIBERATELY: `seq` of an attrset does not force its members, so this
  # never reaches into a dependency's own surface.
  flake.tests.entry.test-the-defaulted-entry-forces-every-dependency =
    let
      root = import ../..;
      dispatched = if builtins.isFunction root then root { } else root;
    in
    {
      expr = builtins.seq dispatched "forced";
      expected = "forced";
    };

  # ★★★ THE SHIM'S OWN `wire` DEFAULT, AND IT IS WHAT EVERY HERMETIC CELL ABOVE RESTS ON. `paths` is
  # the `deps` half of the record the shim's body hands to `wire` — it is the attrset `./lib`
  # RECEIVES only while `wire`'s own default is `{ deps, fetch, lock }: import ./lib deps`, and no cell
  # above reads that default: the two hermetic cells REPLACE `wire` with `args: args`, the forcing
  # cell stops at WHNF of whatever `wire` returned, and the surface cell compares `attrNames`, which
  # `./lib`'s structure fixes independently of its arguments.
  #
  # ★★ THE READING IS IRREDUCIBLY TEXTUAL, AND THAT IS THE SEAM'S OWN REASON FOR EXISTING: Nix
  # publishes WHETHER a formal has a default and never WHAT it is, so there is no semantic
  # construction to compare against.
  flake.tests.entry.test-the-wire-default-is-the-librarys-own-application = {
    expr = countWire (builtins.readFile ../../default.nix);
    expected = 1;
  };

  # ★★★ THE DISCRIMINATING HALF, IN THREE ARMS BECAUSE THE PREDICATE HAS THREE WAYS TO BE DEAD. Both
  # cells read the one `countWire` binding, and this one exercises it AT AN INPUT THE MAIN ARM DOES
  # NOT USE — assembled fixtures, never `../../default.nix`. `exact` proves it can count the real
  # default at all; `rewired` proves it refuses the one-token corruption the main arm exists to catch;
  # `commented` proves the comment strip is LIVE.
  flake.tests.entry.test-control-the-wire-default-check-discriminates = {
    expr = {
      exact = countWire "wire ? { deps, fetch, lock }: import ./lib deps,";
      rewired = countWire ''wire ? { deps, fetch, lock }: import ./lib (deps // { x = throw "no"; }),'';
      commented = countWire ''
        # wire ? { deps, fetch, lock }: import ./lib deps,
        wire ? { deps, fetch, lock }: import ./lib (deps // { }),
      '';
    };
    expected = {
      exact = 1;
      rewired = 0;
      commented = 0;
    };
  };

  # ★★★ CHANNEL 2 — THE `inputs` OVERRIDE BAG. The shim declares three channels and one precedence: a
  # named formal wins, the bag is next, tested by attrset membership, and the ci lock is the default.
  # Every cell above exercises the LOCK, so a formal transcribed as `x ? dep [ … ]` instead of
  # `x ? inputs.gen-x or (dep [ … ])` leaves its override silently ignored.
  #
  # ★★ TOTAL OVER THE WIRED SET BY CONSTRUCTION. `expr` and `expected` are both derived from `paths`,
  # so the domain is whatever the root wires and never a hand-written list, and the denominator is
  # taken independently by `…-is-the-libs-own-formals`, so an empty map cannot read as a pass.
  flake.tests.entry.test-the-inputs-bag-overrides-every-wired-default =
    let
      overrides = builtins.mapAttrs (formal: _: "the ${formal} override, from the inputs bag") paths;
      bag = builtins.listToAttrs (
        map (formal: {
          name = "gen-" + formal;
          value = overrides.${formal};
        }) (builtins.attrNames paths)
      );
    in
    {
      expr = (import ../.. (pathArgs // { inputs = bag; })).deps;
      expected = overrides;
    };

  # ★★★ `…-defaults-to-its-own-node` COMPARES A REPOSITORY NAME, SO IT CANNOT TELL WHICH LOCK IT
  # READ: two locks naming one repository at two revisions agree on `locked.repo`. Measured
  # 2026-09-16 (`specs/2026-09-15-gen-pin-source-split-spec.md` §2.2): `lock` above left reading the
  # ci lock after `default.nix` had moved to the root lock, and that cell stayed green. There is no
  # independently declared revision to compare against, so the fix is not a comparison: `lock` is
  # read through `seam`, the value `default.nix`'s own `fetch` closes over — the move this file
  # already makes for `resolve`. This cell makes the sharing an obligation: THIS FILE'S OWN TEXT
  # binds `lock` exactly once, to `seam.lock`, and to nothing else anywhere.
  flake.tests.entry.test-the-lock-is-read-through-the-shims-own-seam = {
    expr = lockBindingsOf (builtins.readFile ./entry.nix);
    expected = {
      offending = 0;
      seamBound = 1;
    };
  };

  # ★★ THE DETECTOR IS SHOWN ABLE TO FIRE on each way a second read of the lock comes back, and
  # silent on the permitted shape. ASSEMBLED, NOT WRITTEN: every fixture binding is split inside
  # `lock`, so the main arm's scan of this file does not read the fixtures as bindings of its own.
  flake.tests.entry.test-control-the-lock-provenance-check-discriminates = {
    expr = builtins.mapAttrs (_: lockBindingsOf) {
      permitted = "  lo" + "ck = seam.lock;\n";
      ciLock = "  lo" + "ck = builtins.fromJSON (builtins.readFile ../flake.lock);\n";
      reflowed =
        "  lo" + "ck =\n    builtins.fromJSON\n      (builtins.readFile\n        ../../flake.lock);\n";
      pathBound =
        "  lockPath = ../../flake.lock;\n  lo" + "ck = builtins.fromJSON (builtins.readFile lockPath);\n";
      aliased =
        "  readLock = builtins.readFile;\n  lo" + "ck = builtins.fromJSON (readLock ../../flake.lock);\n";
      secondFile = "  lo" + "ck = import ./lock-reader.nix;\n";
      inherited = "  inherit (import ./lock-reader.nix) lock;\n";
    };
    expected = {
      permitted = {
        offending = 0;
        seamBound = 1;
      };
      ciLock = {
        offending = 1;
        seamBound = 0;
      };
      reflowed = {
        offending = 1;
        seamBound = 0;
      };
      pathBound = {
        offending = 1;
        seamBound = 0;
      };
      aliased = {
        offending = 1;
        seamBound = 0;
      };
      secondFile = {
        offending = 1;
        seamBound = 0;
      };
      inherited = {
        offending = 0;
        seamBound = 0;
      };
    };
  };

  # ★★★ C1: `src` TAKES THE FIXED-OUTPUT RULE, AND `builtins.fetchTree` IS GONE FROM `default.nix`.
  # Upstream Nix's `fetchTree` of a locked `github` node looks its revision up in the git tarball
  # cache per process even when the store path is valid; `fetchTarball` keyed on the node's `narHash`
  # does not, once a read-write evaluation has made that path valid (the rule's `builtins.path`,
  # den #808). This cell is also the one that sees a URL-template typo: C4 cannot on a warm store,
  # because the URL is read only on a miss.
  flake.tests.entry.test-the-fetch-rule-is-the-fixed-output-rule = {
    expr = countFetch (builtins.readFile ../../default.nix);
    expected = {
      fetchTree = 0;
      rule = 1;
      src = 1;
    };
  };

  # ★★ C2: `countFetch` SHOWN ABLE TO FIRE, at inputs the main arm does not use. `planted` is the
  # shipped `fetchTree` line, `commented` proves the comment strip is live, and `urltypo` is the
  # template typo C1 exists to catch.
  flake.tests.entry.test-control-the-fetch-rule-check-discriminates = {
    expr = {
      exact = countFetch (fetchRule + fetchSrcLine);
      planted = countFetch ''src ? segs: "''${builtins.fetchTree lock.nodes.''${fetch segs}.locked}",'';
      commented = countFetch (
        builtins.concatStringsSep "\n" (
          map (l: commentMarker + " " + l) (
            builtins.filter builtins.isString (builtins.split "\n" (fetchRule + fetchSrcLine))
          )
        )
      );
      urltypo = countFetch (builtins.replaceStrings [ ".tar.gz" ] [ ".tar" ] fetchRule + fetchSrcLine);
    };
    expected = {
      exact = {
        fetchTree = 0;
        rule = 1;
        src = 1;
      };
      planted = {
        fetchTree = 1;
        rule = 0;
        src = 0;
      };
      commented = {
        fetchTree = 0;
        rule = 0;
        src = 0;
      };
      urltypo = {
        fetchTree = 0;
        rule = 0;
        src = 1;
      };
    };
  };

  # ★★★ C3: `fetch.locked` REFUSES BY NAME OUTSIDE ITS FORM, and never falls back to `fetchTree`.
  # HERMETIC: each fixture is refused before anything is fetched. A rule blind to a key would instead
  # try to download the all-zero revision, and the cell would red on the network.
  flake.tests.entry.test-fetch-locked-refuses-outside-its-form = {
    expr = {
      git = refusesFetch (
        builtins.removeAttrs githubNode [
          "owner"
          "repo"
        ]
        // {
          type = "git";
          url = "https://github.com/sini/gen-prelude";
        }
      );
      tarball = refusesFetch (
        builtins.removeAttrs githubNode [
          "owner"
          "repo"
        ]
        // {
          type = "tarball";
          url = "https://example.invalid/x.tar.gz";
        }
      );
      extraKey = refusesFetch (githubNode // { host = "ghe.example.invalid"; });
    };
    expected = {
      git = true;
      tarball = true;
      extraKey = true;
    };
  };

  # ★★★ C4: `fetch.locked` IS `fetchTree`, PATH FOR PATH, ON EVERY LOCKED NODE OF THIS LIBRARY'S OWN
  # LOCK. NOT HERMETIC, for the reason `…-forces-every-dependency` is not: it fetches every node. The
  # domain is the lock's node set minus its root, total by construction: `src` is a function over
  # paths in this lock, and the record's `deps` cannot enumerate what it reaches. A rule that always
  # throws passes C3 and reds here; one that names its store path differently reds every node.
  #
  # ★★ BOTH SIDES ARE COPIED by `builtins.path`, each under its own store-path name, never compared as
  # strings: under Determinate's lazy trees `fetchTree`'s string is a virtual path, and so is
  # `fetchTarball`'s on a store miss, and `==` reads a virtual path unequal to the very store path it
  # denotes. The copy is that store path on every evaluator, and keeping each side's own name keeps
  # the name in the identity.
  flake.tests.entry.test-fetch-locked-is-fetchTree-on-every-lock-node =
    let
      nodes = builtins.removeAttrs lock.nodes [ lock.root ];
      nameOf =
        p:
        builtins.head (
          builtins.match "${builtins.storeDir}/[^-]*-(.*)" (builtins.unsafeDiscardStringContext p)
        );
      copied =
        p:
        builtins.path {
          path = p;
          name = nameOf p;
        };
    in
    {
      expr = builtins.mapAttrs (
        _: n: copied (seam.fetch.locked n.locked) == copied (builtins.fetchTree n.locked)
      ) nodes;
      expected = builtins.mapAttrs (_: _: true) nodes;
    };

  # Bench lock resolution (`ci/bench-lock.nix`): must follow `lock.root` across both direct edges
  # and `follows` array paths when duplicate node names exist (never indexing `nodes.${name}`
  # directly or assuming `lock.root == "root"`).
  flake.tests.entry.test-bench-lock-resolves-duplicate-names-follows-and-nondefault-root =
    let
      benchLock = import ../bench-lock.nix;
      fixture = {
        root = "custom-root";
        nodes = {
          custom-root.inputs = {
            gen-prelude = "gen-prelude_2";
            gen-graph = "gen-graph_node";
          };
          gen-graph_node.inputs.gen-prelude = [ "gen-prelude" ];
          gen-prelude.locked = {
            rev = "0000000000000000000000000000000000000000";
            narHash = "sha256-0000000000000000000000000000000000000000000=";
          };
          gen-prelude_2.locked = {
            rev = "2222222222222222222222222222222222222222";
            narHash = "sha256-2222222222222222222222222222222222222222222=";
          };
        };
      };
      direct = benchLock.lockedOf fixture "gen-prelude";
      followed = benchLock.lockedOf fixture [
        "gen-graph"
        "gen-prelude"
      ];
    in
    {
      expr = {
        directRev = direct.rev;
        directHash = direct.narHash;
        followedRev = followed.rev;
        followedHash = followed.narHash;
        # Control: bare-name indexing hits the stale decoy node.
        bareNameIsDecoy = fixture.nodes.gen-prelude.locked.rev != direct.rev;
      };
      expected = {
        directRev = "2222222222222222222222222222222222222222";
        directHash = "sha256-2222222222222222222222222222222222222222222=";
        followedRev = "2222222222222222222222222222222222222222";
        followedHash = "sha256-2222222222222222222222222222222222222222222=";
        bareNameIsDecoy = true;
      };
    };

  flake.tests.entry.test-bench-lock-matches-root-lock-for-every-root-input =
    let
      benchLock = import ../bench-lock.nix;
      rootInputs = builtins.attrNames lock.nodes.${lock.root}.inputs;
      summary = n: {
        inherit (n) rev narHash;
      };
    in
    {
      expr = builtins.listToAttrs (
        map (name: {
          inherit name;
          value = summary (benchLock.lockedOf lock name);
        }) rootInputs
      );
      expected = builtins.listToAttrs (
        map (name: {
          inherit name;
          value = summary lock.nodes.${shimResolve lock [ name ]}.locked;
        }) rootInputs
      );
    };

  flake.tests.entry.test-every-lock-reading-bench-uses-bench-lock =
    let
      benchDir = ../bench;
      benchFiles = builtins.filter (n: lib.hasSuffix ".nix" n) (
        builtins.attrNames (builtins.readDir benchDir)
      );
      hasDirectLockNodes =
        text:
        let
          code = builtins.concatStringsSep "\n" (
            map (l: builtins.head (builtins.split commentMarker l)) (
              builtins.filter builtins.isString (builtins.split "\n" text)
            )
          );
        in
        builtins.match ".*lock[.]nodes[.].*" code != null;
      offenders = builtins.filter (
        f: hasDirectLockNodes (builtins.readFile (benchDir + "/${f}"))
      ) benchFiles;
    in
    {
      expr = {
        inherit offenders;
        # Positive control: the predicate catches a planted direct lock.nodes lookup.
        catchesPlanted = hasDirectLockNodes "node = lock.nodes.\${name}.locked;";
      };
      expected = {
        offenders = [ ];
        catchesPlanted = true;
      };
    };
}
