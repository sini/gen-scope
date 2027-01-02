# THE PER-PROCESS CELLS — fixtures whose verdict is a PROCESS EXIT, one fixture per process.
#
# WHY THESE CANNOT BE SUITE CELLS. Every cell here observes a failure channel `tryEval` does not
# catch — `division by zero` and `infinite recursion encountered` abort the evaluator — so there
# is no message a suite cell could read and no boolean it could return: the assertion IS the exit
# status, read by the runner in `tests-process.nix`, which evaluates each arm in its OWN
# evaluator process. One fixture per process is load-bearing, not hygiene: the (P2) death and the
# under-forcing defect the LATEREAD answering cells exist to catch are INDISTINGUISHABLE inside
# one evaluation — both are anonymous aborts — and only process isolation keeps a death in one
# cell from being diagnosed as the other cell's defect.
#
# Wiring mirrors `bench/eval-memo.nix`: the library's own files imported directly with explicit
# dependencies. Sources arrive as ARGUMENTS rather than through `fetchTree` because the runner
# evaluates inside the build sandbox, where fetching is (correctly) impossible — and because
# `libSrc` is the runner's own seam: the `hctl2` arm evaluates the SAME fixture against a
# deliberately mis-seeded copy of `lib/`.
{
  arm,
  retainedSrc,
  genPreludeSrc,
  genGraphSrc,
  genAlgebraSrc,
  # gen-identity, for the one cell that builds the SHIPPED assembly (`shipped` below).
  genIdentitySrc,
  nixpkgsSrc,
  libSrc,
}:
let
  prelude = import "${genPreludeSrc}/lib";
  # Through gen-graph's own standalone entry, never its bare `./lib`: the root shim's rule, so a
  # formal gained downstream is defaulted downstream instead of re-tracked here by hand. Supplying
  # `prelude` means the entry's own fetching default is never forced, which is what keeps this
  # readable inside the build sandbox.
  graph = import "${genGraphSrc}" { inherit prelude; };
  # gen-algebra's mark readers, which the two guards read a kind value through.
  algebra = import "${genAlgebraSrc}/lib";
  # The registry type check ships with `mkKinds`; the two guards below take it as a formal.
  inherit (import "${libSrc}/cascade.nix" { inherit prelude algebra; })
    kindSetDefect
    sameKindValue
    mkClaim
    mkKind
    mkKinds
    resolveClaims
    ;
  inherit
    (import "${libSrc}/require-scope.nix" {
      inherit prelude kindSetDefect sameKindValue;
    })
    requireScope
    ;
  # The declared relation's input type. The evaluator takes it as a formal like `requireScope`, so
  # this wiring binds it the same way; none of the arms below supplies a relation, so every one of
  # them runs under the evaluator's third state and the guard is never reached.
  inherit (import "${libSrc}/require-declared-dependencies.nix" { inherit graph; })
    requireDeclaredDependencies
    ;
  evalLib = import "${libSrc}/eval.nix" {
    inherit
      prelude
      requireScope
      requireDeclaredDependencies
      graph
      ;
  };
  inherit
    (import "${libSrc}/build-nodes.nix" {
      inherit prelude kindSetDefect;
      key = graph.key "gen-scope";
    })
    mkRoots
    ;
  ag = import "${libSrc}/graph.nix";
  # The declaration constructor, inlined rather than imported: `resolve.nix` is not needed for
  # anything else here, and the record shape is the (K1)-capped one the evaluator checks.
  circular =
    { carrier }:
    f: {
      kind = "circular";
      inherit carrier;
      step = f;
    };

  num = bottom: height: {
    inherit bottom height;
    leq = a: b: a <= b;
    quotient = false;
  };
  qnum = bottom: height: {
    inherit bottom height;
    leq = a: b: a <= b;
    quotient = true;
  };

  scope = mkRoots {
    parentGraph = ag.node "n";
    importGraph = ag.empty;
    decls.n = { };
    kindById = { };
  };
  run =
    attrs: target:
    (evalLib.eval { } (
      {
        children = _self: _id: { };
        imports = _self: _id: [ ];
      }
      // attrs
    ) scope).get
      "n"
      target;

  # ── THE REGISTRY DOOR, PER `eval` OF ONE CONSTANT SCOPE ── `n` evaluations of the one scope
  # `mkRoots` built over a two-kind registry, each answering 1. `mkRoots` admitted that registry
  # value, so no evaluation decides it again: the marginal is the evaluation alone. Built through the
  # SHIPPED assembly (`lib/default.nix`, hence `lib/carry-kinds.nix` and
  # `lib/admitted-kinds-pos.nix`), never a replica of it, so the cell reads the wiring consumers get.
  shipped = import "${libSrc}/default.nix" {
    inherit prelude graph algebra;
    identity = import "${genIdentitySrc}/lib";
  };
  doorScope = shipped.mkRoots {
    parentGraph = shipped.graph.node "n";
    decls.n = { };
    kindById.n = "top";
    kinds = shipped.mkKinds [
      (shipped.mkKind { } "leaf")
      (shipped.mkKind { below = [ "leaf" ]; } "top")
    ];
  };
  doorCost =
    n:
    builtins.foldl' (
      acc: i:
      acc
      +
        (shipped.eval { } {
          children = _self: _id: { };
          imports = _self: _id: [ ];
          v = _self: _id: i - i + 1;
        } doorScope).get
          "n"
          "v"
    ) 0 (builtins.genList (i: i) n);

  # ── A27 CELL 2 — THE ONLY CELL THAT MEASURES D ∖ N. Three members, four lines: the target
  # `t` reads `m`'s checked entry at ONE level only (its own value passes 1 exactly once), `m`
  # reads `q` only from level 3 of its own column on (its own value ≥ 2), and `q`'s step is
  # `builtins.div 1 0`. Under the natural demand `q` is unreachable and the round answers 3 —
  # measured so at `1b222fd`. Under (D3) the completion of `m`'s column walks past level 2,
  # `m`'s step reads `q`, and the answer becomes an ANONYMOUS UNCATCHABLE ABORT — the (P2) cost,
  # priced at the oracle row and pinned here TO FIRE. The cell asserts the exit and (on the
  # control) the answer, never a message: `division by zero` is not `tryEval`-catchable and
  # carries no text of ours.
  lrp2 =
    qStep:
    run {
      t = circular { carrier = num 0 5; } (
        self: _id: _prev:
        let
          tv = self.get "n" "t";
        in
        if tv == 0 then
          1
        else if tv == 1 then
          (
            let
              mv = self.get "n" "m";
            in
            if mv > 90 then 99 else 2
          )
        else if tv < 3 then
          tv + 1
        else
          3
      );
      m = circular { carrier = num 0 5; } (
        self: _id: _prev:
        let
          mv = self.get "n" "m";
        in
        if mv < 2 then mv + 1 else self.get "n" "q"
      );
      q = circular { carrier = num 0 5; } (
        _self: _id: _prev:
        qStep
      );
    } "t";

  # ── A27's UNDEMERR CONTROL, unmoved: a member the demand reaches at NO level must have its
  # STEP APPLIED AT NO LEVEL. The answer 2 at exit 0 is self-witnessing — `e`'s step errors
  # when applied — and it is the bound row's cone rule and this gate agreeing on one class:
  # the gate did not simply widen forcing.
  undemerr = run {
    t = circular { carrier = num 0 2; } (
      self: _id: _prev:
      let
        t = self.get "n" "t";
      in
      if t + 1 >= 2 then 2 else t + 1
    );
    e = circular { carrier = num 0 2; } (
      _self: _id: _prev:
      1 / 0
    );
  } "t";

  # ── THE (F1) DISCHARGE, MEASURED (the A9-row convention: a PASSING pair, never a defect
  # cell). The outer seat's clamp is FLOORED at the walk's own seed: it never reads below the
  # member's domain. This fixture is the one whose first live transition USED to reach below —
  # `m` is first demanded at level 2 (`t` reads its checked entry once, from t's level-3
  # computation), and `m` DESCENDS at its first walked transition 2 → 3, so an unfloored clamp
  # paired levels 1 and 2. The self-read that would force the clamp's own coordinate is steered
  # by the quotient `q`, whose hybrid derivation runs against the LATER snapshot (`qsnap = p1`)
  # — so `m` reads its own entry at the hybrid and at ladder levels ≥ 3, and NEVER at levels
  # ≤ 2: `shadow[1].m` was reachable through the first-transition clamp and through nothing
  # else, which is what makes these arms the floor's measurement. The trace arm asserts ZERO
  # firings of a probe on that level-1 entry — nothing below `f(m)` is read — with the
  # `f1-within` arm as the same channel's live control, and the monotone twin at zero on both
  # sides of the change.
  #
  # WHAT THE PAIR MEASURES. The div arms pin the floor's CONSEQUENCE: the same below-`f(m)`
  # coordinate poisoned with a division by zero, and the descending arm ANSWERS 3 — before the
  # floor it died as an anonymous uncatchable abort, and that loud flip was the engineered
  # signature of exactly this change (a level-0 clamp instead of a floor would have kept it
  # dying: the re-applied step at a bottoms-shaped input runs the poisoned `da == 0` branch
  # itself). No refusal is withdrawn with the read: a persistent first-transition descent is
  # refused by name one transition up (`tests-error.nix`, the first-transition family).
  # `probeAt` selects which `da` value routes `m` through the probe branch: 0 puts the probe on
  # the level-1 entry (below `f(m)` — the trace/div arms), 1 puts it on the level-2 entry (AT
  # `f(m)`, inside the domain — the `f1-within` channel control).
  f1 =
    probeAt: probe: descVal:
    run {
      da = circular { carrier = num 0 6; } (
        self: _id: _prev:
        let
          c = self.get "n" "da";
        in
        if c >= 4 then 4 else c + 1
      );
      q = circular { carrier = qnum 0 9; } (
        self: _id: _prev:
        if self.get "n" "da" >= 2 then 8 else 0
      );
      m = circular { carrier = num 0 9; } (
        self: _id: _prev:
        let
          qv = (self.getRepresentative "n" "q").representative;
        in
        if qv == 8 then
          builtins.seq (self.get "n" "m") descVal
        else if self.get "n" "da" == probeAt then
          probe
        else
          5
      );
      t = circular { carrier = num 0 9; } (
        self: _id: _prev:
        let
          tv = self.get "n" "t";
        in
        if tv < 2 then
          tv + 1
        else if tv == 2 then
          (
            let
              mv = self.get "n" "m";
            in
            if mv > 90 then 99 else 3
          )
        else
          3
      );
    } "t";
  # ── EG-B — THE OUTER SEAT'S HYBRID DEATH, NAMED. A shared round whose WALKED member itself
  # descends: the outer seat probes the descent by re-applying the member's step at a clamped
  # pair whose halves come from DIFFERENT levels by design, so the accessor can serve a
  # coordinate combination the program's own trajectory never produces — here `(c = 0, q = 1)`:
  # on every real level members and qsnap are the same map, so `q == 1` implies `c >= 1`; at
  # the hybrid `c` is clamped back to 0 while `q` derives at the later snapshot where `c == 1`.
  # At that pair the step demands `z`, an entry NOTHING on the trajectory reads (SM§2.4a's
  # EXISTENCE axis), and `z`'s step is `div 1 0` — not `tryEval`-catchable, so the abort is
  # uncatchable BY SUBSTRATE and the reachable repair is the NAME, never a catch (ADR-0025 §1).
  # `c` ascends 0..4, `z` never moves on the trajectory, `q` is a quotient (excluded from the
  # universe by `memberEligible`): the TARGET is the ONLY descending instance — the honest
  # probe, which no non-target seat can re-mask. The ctl arms are the SAME universe refusing
  # BY NAME (`!ascends`, iteration 1): `z`'s mere membership forces nothing, the hybrid read is
  # the whole death. The mask arm adds a descending NON-target `d` — the bounds cell: it dies
  # at the walked member's own clamp, named the same way.
  drv = circular { carrier = num 0 4; } (
    self: _id: _prev:
    let
      c = self.get "n" "c";
    in
    if c >= 4 then 4 else c + 1
  );
  egbWith = tstep: {
    c = drv;
    # never forced on the real trajectory
    z = circular { carrier = num 0 8; } (
      _self: _id: _prev:
      builtins.div 1 0
    );
    # a QUOTIENT — excluded from the universe
    q = circular { carrier = qnum 0 4; } (
      self: _id: _prev:
      if self.get "n" "c" >= 1 then 1 else 0
    );
    # the TARGET; descends 5 -> 0
    t2 = circular { carrier = num 0 5; } tstep;
  };
  egbHybridStep =
    self: _id: _prev:
    let
      c = self.get "n" "c";
      q = (self.getRepresentative "n" "q").representative;
    in
    if c == 0 && q == 1 then
      self.get "n" "z"
    else if c == 0 then
      5
    else
      0;
  egb = run (egbWith egbHybridStep) "t2";
  # identical universe; the hybrid-only branch returns the same persistent 5 — refuses by name
  egbCtlNoz = run (egbWith (
    self: _id: _prev:
    let
      c = self.get "n" "c";
      q = (self.getRepresentative "n" "q").representative;
    in
    if c == 0 && q == 1 then
      5
    else if c == 0 then
      5
    else
      0
  )) "t2";
  # no quotient branch at all — the clamp is reached without the quotient trick
  egbCtlPlain = run (egbWith (
    self: _id: _prev:
    if self.get "n" "c" == 0 then 5 else 0
  )) "t2";
  # the obvious probe: a descending NON-target member beside the descending target
  egbMask = run (
    egbWith egbHybridStep
    // {
      d = circular { carrier = num 0 5; } (
        self: _id: _prev:
        if self.get "n" "c" <= 0 then 5 else 0
      );
    }
  ) "t2";

  # ── U1-h · an `nta` cycle pays the stated price ──
  # A `tree` host whose one NTA's key set reads `n`, and `n` counts the host's children through the
  # published composed read — which includes the `nta` ones. The key set therefore depends on a value
  # that depends on the children the key set decides. Unit 1 adds no re-entry guard: the production
  # evaluator dies anonymously on Nix's own abort, the debug evaluator refuses the same cycle BY NAME
  # (the absence clause's live control), and the same fixture keyed on a constant answers 1.
  ntaCyc =
    keyed: evaluator:
    let
      kinds = mkKinds [
        (mkKind {
          nta.sub = self: id: {
            g =
              if keyed self id > 99 then
                { }
              else
                {
                  k = [
                    {
                      attr = "defs";
                      def = 0;
                      at = [ "s" ];
                    }
                  ];
                };
          };
        } "tree")
      ];
    in
    (evaluator { }
      {
        children = _: _: { };
        defs = _: id: if id == "h" then [ { s = { }; } ] else [ ];
        n = self: id: builtins.length (builtins.attrNames (self._childRecords id));
        # U1-i's memo probe: one trace per APPLICATION of the attribute body.
        probe = _: _: builtins.trace "F1-PROBE" 1;
      }
      {
        nodes.h = {
          id = "h";
          kind = "tree";
          parent = null;
          decls = { };
        };
        nodeOrder = [ "h" ];
        inherit kinds;
      }
    );
  ntaByN = self: id: self.get id "n";
  ntaConst = _: _: 0;
  ntaChild = evalLib.mintNtaId {
    host = "h";
    name = "sub";
    group = "g";
    key = "k";
  };

  # U1-i · one memo: the child's attribute read through `get` twice, through `_eval` once and reached
  # once through enumeration, and its body applies ONCE.
  ntaMemo =
    let
      ev = ntaCyc ntaConst evalLib.eval;
    in
    builtins.seq (ev.get ntaChild "probe") (
      builtins.seq (ev.get ntaChild "probe") (
        builtins.seq (ev.node ntaChild)._eval.probe (
          builtins.seq (builtins.length (builtins.attrNames (ev._childRecords "h"))) (
            (ev._childRecords "h").${ntaChild}._eval.probe
          )
        )
      )
    );

  # U2.0-c · one evaluation per node. Three children, each carrying one
  # grandchild. A child (depth 1) or a grandchild (depth 2, read inside its host's own body) is read
  # through the host's record with `getNta` AND by identifier, in either order, and its probe
  # applies ONCE: n firings. The live control reads by identifier through a SECOND evaluation: 2n.
  onceKeys = [
    "a"
    "b"
    "c"
  ];
  onceAddr = at: {
    attr = "defs";
    def = 0;
    inherit at;
  };
  # `_`: a distinct argument per call is a distinct evaluation with its own memo.
  onceEval =
    _:
    evalLib.eval { }
      {
        children = _: _: { };
        defs =
          self: id:
          let
            d = (self.node id).decls;
          in
          if d ? seed then
            map (e: e.value) d.seed
          else
            [
              (builtins.listToAttrs (
                map (k: {
                  name = k;
                  value.s = { };
                }) onceKeys
              ))
            ];
        probe = _: _: builtins.trace "F1-PROBE" 1;
        inner = self: _: self.getNta "sub" "g" "k" "probe";
        viaD1 = self: _: builtins.foldl' (acc: k: acc + self.getNta "sub" "g" k "probe") 0 onceKeys;
        viaD2 = self: _: builtins.foldl' (acc: k: acc + self.getNta "sub" "g" k "inner") 0 onceKeys;
        # U2.0-f: the host attribute every child reads through `getHostAt`, and the live control's
        # read of it through a SECOND evaluation per child.
        pos =
          _: _:
          builtins.trace "F1-PROBE" {
            sub.g = builtins.listToAttrs (
              map (k: {
                name = k;
                value = 1;
              }) onceKeys
            );
          };
        hostRead = self: _: self.getHostAt "pos";
        hostReadCtl = _: id: ((onceEval id).get "h" "pos").sub.g.${(evalLib.decodeNta id).key};
        viaHost = self: _: builtins.foldl' (acc: k: acc + self.getNta "sub" "g" k "hostRead") 0 onceKeys;
        viaHostCtl =
          self: _: builtins.foldl' (acc: k: acc + self.getNta "sub" "g" k "hostReadCtl") 0 onceKeys;
      }
      {
        nodes.h = {
          id = "h";
          kind = "nest";
          parent = null;
          decls = { };
        };
        nodeOrder = [ "h" ];
        kinds = mkKinds [
          (mkKind {
            nta.sub = self: id: {
              g =
                if id == "h" then
                  builtins.listToAttrs (
                    map (k: {
                      name = k;
                      value = [ (onceAddr [ k ]) ];
                    }) onceKeys
                  )
                else if builtins.head (self.get id "defs") ? s then
                  { k = [ (onceAddr [ "s" ]) ]; }
                else
                  { };
            };
          } "nest")
        ];
      };
  onceChild =
    k:
    evalLib.mintNtaId {
      host = "h";
      name = "sub";
      group = "g";
      key = k;
    };
  onceGrand =
    k:
    evalLib.mintNtaId {
      host = (onceChild k);
      name = "sub";
      group = "g";
      key = "k";
    };
  once =
    depth: recordFirst: split:
    let
      ev = onceEval 1;
      evById = if split then onceEval 2 else ev;
      viaRecord = ev.get "h" (if depth == 1 then "viaD1" else "viaD2");
      byId = builtins.foldl' (
        acc: k: acc + evById.get ((if depth == 1 then onceChild else onceGrand) k) "probe"
      ) 0 onceKeys;
    in
    if recordFirst then
      builtins.seq viaRecord (viaRecord + byId)
    else
      builtins.seq byId (viaRecord + byId);

  # U2.0-h — the `nta` channel's cost per child. A host with `n` children,
  # each seeded by one two-step address into the host's `defs`, reads every child through its own
  # record with `getNta`, and each child reads its seed and its host's `pos` at its coordinates
  # with `getHostAt`: the seed read, the channel and the host read, once per child. The runner
  # reads the evaluator's thunk count at two sizes; the per-eval constants cancel in the
  # difference, which is the marginal per child. The value is 2n.
  childCost =
    n:
    let
      keys = map toString (builtins.genList (i: i) n);
      table =
        v:
        builtins.listToAttrs (
          map (k: {
            name = k;
            value = v;
          }) keys
        );
      ev =
        evalLib.eval { }
          {
            children = _: _: { };
            defs =
              self: id:
              let
                d = (self.node id).decls;
              in
              if d ? seed then map (e: e.value) d.seed else [ (table { v = 1; }) ];
            pos = _: _: { sub.g = table 1; };
            leaf = self: id: builtins.head (self.get id "defs") + self.getHostAt "pos";
            sum = self: _: builtins.foldl' (acc: k: acc + self.getNta "sub" "g" k "leaf") 0 keys;
          }
          {
            nodes.h = {
              id = "h";
              kind = "nest";
              parent = null;
              decls = { };
            };
            nodeOrder = [ "h" ];
            kinds = mkKinds [
              (mkKind {
                nta.sub =
                  _: id:
                  if id == "h" then
                    {
                      g = builtins.mapAttrs (k: _: [
                        {
                          attr = "defs";
                          def = 0;
                          at = [
                            k
                            "v"
                          ];
                        }
                      ]) (table null);
                    }
                  else
                    { };
              } "nest")
            ];
          };
    in
    ev.get "h" "sum";

  # The spawn channel's walk cost per child. A host spawns `n` leaf children as an
  # attribute set, and the program walks `allNodeIds` and reads one attribute per node: the walk the
  # child order rides on, and every leaf's two empty child channels. The value is n + 1 + (n + 1).
  walkCost =
    n:
    let
      kids = builtins.listToAttrs (
        builtins.genList (i: {
          name = "c${toString i}";
          value = { };
        }) n
      );
      ev =
        evalLib.eval { }
          {
            children = _: _: { };
            v = _: _: 1;
          }
          (mkRoots {
            kinds = mkKinds [
              (mkKind { } "leaf")
              (mkKind {
                below = [ "leaf" ];
                spawns.leaf.produced = "leaf";
                spawns.leaf.builder = _: id: if id == "h" then kids else { };
              } "host")
            ];
            parentGraph = ag.node "h";
            decls.h = { };
            kindById.h = "host";
          });
    in
    builtins.length ev.allNodeIds + builtins.foldl' (a: i: a + ev.get i "v") 0 ev.allNodeIds;

  # Selected-root chain (no spawn, with parseParent): linear listing in chain length n.
  walkChainCost =
    n:
    let
      ids = builtins.genList (i: "r${toString i}") n;
      edges = builtins.genList (i: ag.edge "r${toString (i + 1)}" "r${toString i}") (n - 1);
      childMap = builtins.listToAttrs (
        builtins.genList (i: {
          name = "r${toString i}";
          value = if i + 1 < n then [ "r${toString (i + 1)}" ] else [ ];
        }) n
      );
      ev =
        evalLib.eval { parseParent = _: null; }
          {
            children =
              self: id:
              builtins.listToAttrs (
                map (c: {
                  name = c;
                  value = self.node c;
                }) (childMap.${id} or [ ])
              );
            imports = _: _: [ ];
          }
          (mkRoots {
            parentGraph = ag.overlays ([ (ag.node "r0") ] ++ edges);
            importGraph = ag.empty;
            decls = builtins.listToAttrs (
              map (id: {
                name = id;
                value = { };
              }) ids
            );
            kindById = { };
          });
    in
    builtins.length ev.allNodeIds;

  # Selected-root diamonds (L layers = 3*L roots, no spawn, with parseParent): linear in L.
  walkDiamondCost =
    L:
    let
      ids = prelude.concatMap (i: [
        "a${toString i}"
        "b${toString i}"
        "c${toString i}"
      ]) (builtins.genList (i: i) L);
      kidsOf =
        id:
        let
          pfx = builtins.substring 0 1 id;
          idx = builtins.fromJSON (builtins.substring 1 (builtins.stringLength id - 1) id);
        in
        if pfx == "a" then
          [
            "b${toString idx}"
            "c${toString idx}"
          ]
        else if idx + 1 < L then
          [ "a${toString (idx + 1)}" ]
        else
          [ ];
      ev =
        evalLib.eval { parseParent = _: null; }
          {
            children =
              self: id:
              builtins.listToAttrs (
                map (c: {
                  name = c;
                  value = self.node c;
                }) (kidsOf id)
              );
            imports = _: _: [ ];
          }
          (mkRoots {
            parentGraph = ag.overlays (map ag.node ids);
            importGraph = ag.empty;
            decls = builtins.listToAttrs (
              map (id: {
                name = id;
                value = { };
              }) ids
            );
            kindById = { };
          });
    in
    builtins.length ev.allNodeIds;

  # Mixed-scope tail: a selected-root edge at root 0 followed by a host spawning n leaves.
  mixedSpawnTailCost =
    n:
    let
      kids = builtins.listToAttrs (
        builtins.genList (i: {
          name = "c${toString i}";
          value = { };
        }) n
      );
      ev =
        evalLib.eval { }
          {
            children = self: id: if id == "r0" then { r1 = self.node "r1"; } else { };
            v = _: _: 1;
          }
          (mkRoots {
            kinds = mkKinds [
              (mkKind { } "leaf")
              (mkKind {
                below = [ "leaf" ];
                spawns.leaf.produced = "leaf";
                spawns.leaf.builder = _: id: if id == "h" then kids else { };
              } "host")
            ];
            parentGraph = ag.overlays [
              (ag.node "r0")
              (ag.node "r1")
              (ag.node "h")
            ];
            decls = {
              r0 = { };
              r1 = { };
              h = { };
            };
            kindById.h = "host";
          });
    in
    builtins.length ev.allNodeIds + builtins.foldl' (a: i: a + ev.get i "v") 0 ev.allNodeIds;

  # Spawned comb / chain with the ONLY selected-root edge at depth d below spawned nodes
  # (`w > 0` for comb, `w = 0` for chain), compared against its `edge = false` twin.
  walkSpawnDeepRootCost =
    d: w: edge:
    let
      range = n: builtins.genList (i: i) n;
      sid = i: if i == 0 then "h" else "s${toString i}";
      kinds = mkKinds (
        [ (mkKind { } "leaf") ]
        ++ map (
          i:
          if i == d then
            mkKind { } "k${toString i}"
          else
            mkKind ({
              below = (if w > 0 then [ "leaf" ] else [ ]) ++ [ "k${toString (i + 1)}" ];
              spawns =
                (
                  if w > 0 then
                    {
                      a = {
                        produced = "leaf";
                        builder =
                          _: _:
                          map (j: {
                            name = "l${toString i}_${toString j}";
                            value = { };
                          }) (range w);
                      };
                    }
                  else
                    { }
                )
                // {
                  x = {
                    produced = "k${toString (i + 1)}";
                    builder = _: _: [
                      {
                        name = sid (i + 1);
                        value = { };
                      }
                    ];
                  };
                };
            }) "k${toString i}"
        ) (builtins.genList (i: d - i) (d + 1))
      );
      roots = mkRoots {
        inherit kinds;
        parentGraph = ag.overlays [
          (ag.node "h")
          (ag.node "r")
        ];
        importGraph = ag.empty;
        decls = {
          h = { };
          r = { };
        };
        kindById = {
          h = "k0";
          r = "leaf";
        };
      };
      parseParent =
        id:
        if id == "h" || id == "r" then
          null
        else if builtins.substring 0 1 id == "l" then
          sid (builtins.fromJSON (builtins.head (builtins.match "l([0-9]+)_.*" id)))
        else
          sid (builtins.fromJSON (builtins.substring 1 9 id) - 1);
      ev = evalLib.eval { inherit parseParent; } {
        children = self: id: if edge && id == sid d then { r = self.node "r"; } else { };
        imports = _: _: [ ];
      } roots;
    in
    builtins.length ev.allNodeIds;

  # Deep root edge at the bottom of an `nta` spine (`mode = "nta"`) or a mixed spine
  # (`mode = "mixed"`, spawned top half then `nta` bottom half), compared against `edge = false`.
  walkSpineDeepRootCost =
    mode: d: edge:
    let
      depth = id: builtins.length (builtins.filter builtins.isList (builtins.split "sub1:" id));
      isNta = id: builtins.match "nta:.*" id != null;
      level =
        id:
        if id == "h" then
          0
        else if mode == "nta" then
          depth id
        else
          builtins.fromJSON (builtins.substring 1 9 id);
      half = d / 2;
      mlevel = id: if isNta id then half + depth id else level id;
      kinds =
        if mode == "nta" then
          mkKinds [
            (mkKind { } "leaf")
            (mkKind {
              below = [ "leaf" ];
              spawns.x = {
                produced = "leaf";
                builder = _: _: [ ];
              };
              nta.sub = _: id: if depth id < d then { g.k = [ ]; } else { };
            } "host")
          ]
        else
          mkKinds (
            [ (mkKind { } "leaf") ]
            ++ map (
              i:
              if i == half then
                mkKind {
                  nta.sub = _: id: if mlevel id < d then { g.k = [ ]; } else { };
                } "k${toString i}"
              else
                mkKind {
                  below = [ "k${toString (i + 1)}" ];
                  spawns.x = {
                    produced = "k${toString (i + 1)}";
                    builder = _: _: [
                      {
                        name = "s${toString (i + 1)}";
                        value = { };
                      }
                    ];
                  };
                } "k${toString i}"
            ) (builtins.genList (i: half - i) (half + 1))
          );
      roots = mkRoots {
        inherit kinds;
        parentGraph = ag.overlays [
          (ag.node "h")
          (ag.node "r")
        ];
        importGraph = ag.empty;
        decls = {
          h = { };
          r = { };
        };
        kindById = {
          h = if mode == "nta" then "host" else "k0";
          r = "leaf";
        };
      };
      parseParent =
        id:
        if id == "h" || id == "r" || isNta id then
          null
        else
          let
            i = level id;
          in
          if i == 1 then "h" else "s${toString (i - 1)}";
      atBottom = id: if mode == "nta" then isNta id && depth id == d else isNta id && mlevel id == d;
      ev = evalLib.eval (if mode == "nta" then { } else { inherit parseParent; }) {
        children = self: id: if edge && atBottom id then { r = self.node "r"; } else { };
        imports = _: _: [ ];
      } roots;
    in
    builtins.length ev.allNodeIds;

  # The `nta` channel's cost per child when each child reads through its OWN record's `getNta`. A
  # host with `n` children, each holding one empty-seed child of its own and reading that child's
  # `leaf` through `getNta`, so every child's accessor is built AND read: the per-child path
  # `childCost` never forces, since only its host calls `getNta`. The runner pins the marginal per
  # child exactly. The value is 2n.
  ntaReadCost =
    n:
    let
      keys = map toString (builtins.genList (i: i) n);
      ev =
        evalLib.eval { }
          {
            children = _: _: { };
            depth = self: id: if id == "h" then 0 else self.getHostAt "pos";
            pos =
              self: id:
              let
                d = self.get id "depth" + 1;
              in
              if id == "h" then
                {
                  sub.g = builtins.listToAttrs (
                    map (k: {
                      name = k;
                      value = d;
                    }) keys
                  );
                }
              else
                { sub.g.x = d; };
            leaf = self: id: self.get id "depth";
            mid = self: _: self.getNta "sub" "g" "x" "leaf";
            sum = self: _: builtins.foldl' (acc: k: acc + self.getNta "sub" "g" k "mid") 0 keys;
          }
          (mkRoots {
            parentGraph = ag.node "h";
            decls.h = { };
            kindById.h = "nest";
            kinds = mkKinds [
              (mkKind {
                nta.sub =
                  self: id:
                  if id == "h" then
                    {
                      g = builtins.listToAttrs (
                        map (k: {
                          name = k;
                          value = [ ];
                        }) keys
                      );
                    }
                  else if self.get id "depth" == 1 then
                    { g.x = [ ]; }
                  else
                    { };
              } "nest")
            ];
          });
    in
    ev.get "h" "sum";

  # U2.0-g — a same-kind `nta` chain of depth `n`, one empty-seed child per node, bounded by a
  # `depth` read through `getHostAt`. `what` picks the read: every id (`allNodeIds`), the
  # deepest node's `depth` by its identifier, or (`record`) the same `depth` reached through each
  # host's own record with `getNta`, which never names an identifier. The verdict is the
  # evaluator's own function-call count at two depths, read by the runner: a host resolved twice
  # per level costs 2^depth; for `record`, the symbol table's bytes at two depths.
  chain =
    what: n:
    let
      ev =
        evalLib.eval { }
          {
            children = _: _: { };
            imports = _: _: [ ];
            depth = self: id: if id == "r" then 0 else self.getHostAt "pos";
            pos = self: id: { sub.g.k = self.get id "depth" + 1; };
            deep =
              self: id: if self.get id "depth" < n then self.getNta "sub" "g" "k" "deep" else self.get id "depth";
          }
          (mkRoots {
            parentGraph = ag.node "r";
            importGraph = ag.empty;
            decls.r = { };
            kindById.r = "tree";
            kinds = mkKinds [
              (mkKind {
                nta.sub = self: id: if self.get id "depth" < n then { g.k = [ ]; } else { };
              } "tree")
            ];
          });
      deepest = builtins.foldl' (
        h: _:
        evalLib.mintNtaId {
          host = h;
          name = "sub";
          group = "g";
          key = "k";
        }
      ) "r" (builtins.genList (x: x) n);
    in
    if what == "ids" then
      builtins.length ev.allNodeIds
    else if what == "record" then
      ev.get "r" "deep"
    else
      ev.get deepest "depth";

  # The two `==`-collapsing folds' cost, beside the constructions their specs
  # reject, built here (never in lib/) as the runner's live controls. Each value is `deepSeq`'d,
  # so a counter reads the whole fold and never an unforced spine.
  inherit (import "${libSrc}/folds.nix" { inherit prelude; }) folds;
  forced = r: v: builtins.deepSeq r v;
  # `n` fragments, each its own host under three shared keys, and one leaf every fragment writes
  # equal (`same` and `absorb` over n contributors). The value is the hand-derived host count, n.
  # The fold takes contributor edges, so its arm is handed `fleetEdgesOf`, built by the same
  # `genList` as the controls' bare `fleetOf` rather than by a projection over it: the cell prices
  # the fold over edges, not a lift beside it.
  hostAt =
    i:
    let
      h = "h${toString i}";
    in
    {
      nixosConfigurations.${h} = i;
      deploy.nodes.${h}.hostname = h;
      colmena.${h} = i;
      meta.domain = "example";
    };
  fleetOf = n: builtins.genList hostAt n;
  fleetEdgesOf =
    n:
    builtins.genList (i: {
      site = "h${toString i}";
      value = hostAt i;
    }) n;
  deepRead = r: forced r (builtins.length (builtins.attrNames r.deploy.nodes));
  # The rejected constructions. `foldl'` over a recursive `//`, which copies the accumulator once
  # per fragment (Ren's shape); and `byKey`'s per-key `filter`, a scan of every fragment per key.
  deepMerge2 =
    a: b:
    a
    // builtins.mapAttrs (
      k: v:
      if !(a ? ${k}) then
        v
      else if builtins.isAttrs v && builtins.isAttrs a.${k} then
        deepMerge2 a.${k} v
      else if a.${k} == v then
        v
      else
        throw "conflict at ${k}"
    ) b;
  deepFoldl = vs: builtins.foldl' deepMerge2 { } vs;
  deepFilter =
    key: vs:
    let
      ks = prelude.unique (builtins.concatMap builtins.attrNames vs);
      step =
        k:
        let
          xs = map (v: v.${k}) (builtins.filter (v: v ? ${k}) vs);
        in
        if builtins.length xs == 1 then
          builtins.head xs
        else if builtins.all builtins.isAttrs xs then
          deepFilter "${key}.${k}" xs
        else
          folds.same "${key}.${k}" (
            map (x: {
              site = "-";
              value = x;
            }) xs
          );
    in
    builtins.listToAttrs (
      map (k: {
        name = k;
        value = step k;
      }) ks
    );
  deepCost =
    impl: n:
    deepRead (
      if impl == "fold" then
        folds.mergeAttrsDeep "k" (fleetEdgesOf n)
      else
        {
          foldl = deepFoldl;
          filter = deepFilter "k";
        }
        .${impl}
          (fleetOf n)
    );
  # `edgesOf at n` — `n` contributor edges sited `c0`, `c1`, …, each value `at i`, built by the same
  # `genList` the bare-value control arms use.
  edgesOf =
    at: n:
    builtins.genList (i: {
      site = "c${toString i}";
      value = at i;
    }) n;
  # `n` distinct elements, each twice. Strings carry the text-keyed table; the rejected arm finds
  # each kept string's twins by a scan of the whole list. The value is the hand-derived class count.
  setCost =
    impl: n:
    let
      at = i: "s${toString (builtins.div i 2)}";
      vs = builtins.genList at (2 * n);
      scan = map (k: builtins.filter (v: v == k) vs) (prelude.unique vs);
      r = if impl == "fold" then folds.set "k" (edgesOf at (2 * n)) else scan;
    in
    forced r (builtins.length r);
  # Non-strings have no total key: `n` distinct attrsets, each twice, through the fold's one pass;
  # the reference arm is `unique`'s own fold over the same list, the cost the pass is stated at.
  # `n` copies of ONE attrset (u = 1): every element after the first is a twin, so a construction
  # that copies its twin list per twin is quadratic here where the pairs fixture (u = n/2) cannot
  # see it. The value is the hand-derived twin count, n - 1 + 1 = n (the kept element's twins plus
  # itself).
  setOneCost =
    n:
    let
      r = folds.set "k" (edgesOf (_: { v = 1; }) n);
    in
    forced r (n - 1 + builtins.length r);
  setAttrsCost =
    impl: n:
    let
      at = i: { v = builtins.div i 2; };
      r =
        if impl == "fold" then
          folds.set "k" (edgesOf at (2 * n))
        else
          prelude.unique (builtins.genList at (2 * n));
    in
    forced r (builtins.length r);

  # ── THE QUOTIENT AT `same` AND `mintStrata` (ADR-0034) ──
  # A text carrying one store path; `--readonly-mode` computes the path and writes nothing.
  ctxText = "${builtins.substring 0 0 (toString (builtins.toFile "proc-ctx" "a"))}x";
  # `n` fragments of one text carrying one context, through `same`: every twin is absorbed. The
  # value is the hand-derived fragment count, n.
  sameTwinsCost =
    n:
    let
      r = folds.same "k" (edgesOf (_: ctxText) n);
    in
    forced r (n - 1 + builtins.length (builtins.attrNames (builtins.getContext r)));
  # `n` emitters of ONE node, each writing its own content key: nothing collapses, and the content
  # twins are gathered in one pass. The rejected arm finds each key's contributors by a scan of every
  # record per key. The value is the hand-derived key count, n.
  disjointEmitters =
    n:
    builtins.genList (i: {
      pass = 0;
      identifier = "n";
      kind = "k";
      relata = { };
      content."k${toString i}" = "v";
      site = "e${toString i}";
    }) n;
  mintDisjointCost =
    impl: n:
    let
      es = disjointEmitters n;
      r =
        if impl == "fold" then
          (shipped.mintStrata { } es).nodes.n.content
        else
          builtins.listToAttrs (
            map (k: {
              name = k;
              value = map (e: e.content.${k}) (builtins.filter (e: e.content ? ${k}) es);
            }) (builtins.concatMap (e: builtins.attrNames e.content) es)
          );
    in
    forced r (builtins.length (builtins.attrNames r));
  # Two emitters of one node whose content contains itself: `mintStrata` accepts it, so the
  # quotient must not walk it. A walk, or a scan before one, overflows past `tryEval`, which is why
  # this cell is a process exit. The value is the self-containing set's field count, 2.
  mintCyclic =
    let
      s = {
        self = s;
        v = "x";
      };
      emit = site: {
        pass = 0;
        identifier = "n";
        kind = "k";
        relata = { };
        content.s = s;
        inherit site;
      };
      r = shipped.mintStrata { } [
        (emit "a")
        (emit "b")
      ];
    in
    builtins.length (builtins.attrNames r.nodes.n.content.s.self);

  mintHelloSingle =
    let
      pkgs = import nixpkgsSrc { system = "x86_64-linux"; };
      emit = content: {
        pass = 0;
        identifier = "n";
        kind = "k";
        relata = { };
        inherit content;
        site = "a";
      };
      rTop = shipped.mintStrata { } [ (emit { pkg = pkgs.hello; }) ];
      rRec = shipped.mintStrata { } [
        (emit {
          cfg = {
            pkg = pkgs.hello;
          };
        })
      ];
      rList = shipped.mintStrata { } [ (emit { pkgs = [ pkgs.hello ]; }) ];
    in
    rTop.nodes.n.content.pkg.outPath == pkgs.hello.outPath
    && rRec.nodes.n.content.cfg.pkg.outPath == pkgs.hello.outPath
    && (builtins.head rList.nodes.n.content.pkgs).outPath == pkgs.hello.outPath;

  mintNestedStdenvFodCollapse =
    let
      pkgs = import nixpkgsSrc { system = "x86_64-linux"; };
      mkFod =
        tag:
        pkgs.stdenv.mkDerivation {
          name = "mint-process-fod";
          dontUnpack = true;
          buildCommand = "echo ${tag} > $out";
          outputHashMode = "flat";
          outputHashAlgo = "sha256";
          outputHash = builtins.hashString "sha256" "mint-process-fixed-payload";
        };
      emit = site: drv: {
        pass = 0;
        identifier = "n";
        kind = "k";
        relata = { };
        content.cfg = {
          pkg = drv;
        };
        inherit site;
      };
    in
    (shipped.mintStrata { } [
      (emit "a" (mkFod "a"))
      (emit "b" (mkFod "b"))
    ]).strata;

  mintHelloBesideNestedFodCollapse =
    let
      pkgs = import nixpkgsSrc { system = "x86_64-linux"; };
      mkFod =
        tag:
        pkgs.stdenv.mkDerivation {
          name = "mint-process-fod";
          dontUnpack = true;
          buildCommand = "echo ${tag} > $out";
          outputHashMode = "flat";
          outputHashAlgo = "sha256";
          outputHash = builtins.hashString "sha256" "mint-process-fixed-payload";
        };
    in
    (shipped.mintStrata { } [
      {
        pass = 0;
        identifier = "n";
        kind = "k";
        relata = { };
        content = {
          big = pkgs.hello;
          p = {
            q = mkFod "a";
          };
        };
        site = "a";
      }
      {
        pass = 0;
        identifier = "n";
        kind = "k";
        relata = { };
        content.p = {
          q = mkFod "b";
        };
        site = "b";
      }
    ]).strata;

  # Colliding composite beside `big = pkgs.hello` forces both whole records deeply (as on main),
  # so bare FODs at `p.q` or `p.q.r.s.t` and a string with store context at `p.q` all abort loudly
  # on stack overflow rather than serving with silent context loss.
  mintHelloBesideBareFodCollapse =
    let
      pkgs = import nixpkgsSrc { system = "x86_64-linux"; };
      mkBareFod =
        tag:
        builtins.derivation {
          name = "mint-process-bare-fod";
          system = "x86_64-linux";
          builder = "/bin/sh";
          args = [
            "-c"
            "echo ${tag} > $out"
          ];
          outputHashMode = "flat";
          outputHashAlgo = "sha256";
          outputHash = builtins.hashString "sha256" "mint-process-bare-payload";
        };
    in
    (shipped.mintStrata { } [
      {
        pass = 0;
        identifier = "n";
        kind = "k";
        relata = { };
        content = {
          big = pkgs.hello;
          p.q = mkBareFod "a";
        };
        site = "a";
      }
      {
        pass = 0;
        identifier = "n";
        kind = "k";
        relata = { };
        content.p.q = mkBareFod "b";
        site = "b";
      }
    ]).strata;

  mintHelloBesideDeepFodCollapse =
    let
      pkgs = import nixpkgsSrc { system = "x86_64-linux"; };
      mkBareFod =
        tag:
        builtins.derivation {
          name = "mint-process-deep-fod";
          system = "x86_64-linux";
          builder = "/bin/sh";
          args = [
            "-c"
            "echo ${tag} > $out"
          ];
          outputHashMode = "flat";
          outputHashAlgo = "sha256";
          outputHash = builtins.hashString "sha256" "mint-process-deep-payload";
        };
    in
    (shipped.mintStrata { } [
      {
        pass = 0;
        identifier = "n";
        kind = "k";
        relata = { };
        content = {
          big = pkgs.hello;
          p.q.r.s.t = mkBareFod "a";
        };
        site = "a";
      }
      {
        pass = 0;
        identifier = "n";
        kind = "k";
        relata = { };
        content.p.q.r.s.t = mkBareFod "b";
        site = "b";
      }
    ]).strata;

  mintHelloBesideStringCtxCollapse =
    let
      pkgs = import nixpkgsSrc { system = "x86_64-linux"; };
      ctxFod = builtins.derivation {
        name = "mint-process-str-ctx";
        system = "x86_64-linux";
        builder = "/bin/sh";
        args = [
          "-c"
          "echo ctx > $out"
        ];
        outputHashMode = "flat";
        outputHashAlgo = "sha256";
        outputHash = builtins.hashString "sha256" "mint-process-str-ctx-payload";
      };
    in
    (shipped.mintStrata { } [
      {
        pass = 0;
        identifier = "n";
        kind = "k";
        relata = { };
        content = {
          big = pkgs.hello;
          p.q = "x";
        };
        site = "a";
      }
      {
        pass = 0;
        identifier = "n";
        kind = "k";
        relata = { };
        content.p.q = (builtins.substring 0 0 ctxFod.outPath) + "x";
        site = "b";
      }
    ]).strata;

  # One node, `e` emitters sharing the same `k` scalar keys, `.strata` read: pins linear growth
  # in the number of colliding emitters (no quadratic list/set copying per collision).
  mintSharedEmitters =
    e: k:
    let
      sharedContent = builtins.listToAttrs (
        builtins.genList (j: {
          name = "k${toString j}";
          value = j;
        }) k
      );
      es = builtins.genList (i: {
        pass = 0;
        identifier = "n";
        kind = "k";
        relata = { };
        content = sharedContent;
        site = "e${toString i}";
      }) e;
    in
    (shipped.mintStrata { } es).strata;

  # Two emitters across `nodes` nodes, each emitter contributing the same `k` scalar keys,
  # `.strata` read: pins linear growth in the number of shared keys per node.
  mintSharedKeys =
    nodes: k:
    let
      sharedContent = builtins.listToAttrs (
        builtins.genList (j: {
          name = "k${toString j}";
          value = j;
        }) k
      );
      es = builtins.concatLists (
        builtins.genList (i: [
          {
            pass = 0;
            identifier = "n${toString i}";
            kind = "k";
            relata = { };
            content = sharedContent;
            site = "a${toString i}";
          }
          {
            pass = 0;
            identifier = "n${toString i}";
            kind = "k";
            relata = { };
            content = sharedContent;
            site = "b${toString i}";
          }
        ]) nodes
      );
    in
    (shipped.mintStrata { } es).strata;

  # One dedup group of `n` claims, each writing its own resource key: the
  # group's per-key combination over `n` keys and `n` contributors. The runner reads the
  # evaluator's function calls at three sizes and requires linear growth; a per-key scan of the
  # group grows as keys × claims. The value is the hand-derived key count, n.
  claimGroup =
    n:
    let
      r =
        resolveClaims { }
          (mkKinds [
            (mkKind {
              dedupKey = _: "g";
              foldFragments = _: es: map (e: e.value) es;
              resolve = c: _: { resources.${c.tag} = c.tag; };
            } "item")
          ])
          (
            builtins.genList (
              i:
              mkClaim {
                kind = "item";
                subject.id_hash = "id-${toString i}";
                tag = "t${toString i}";
              }
            ) n
          );
    in
    builtins.deepSeq [ r.resources r.trace.resources ] (
      builtins.length (builtins.attrNames r.resources.item)
    );
  # Every placed read of a root uses the same two trials and the same published records.
  placedCost =
    k:
    let
      key = i: "c${toString (1000 + i)}";
      builder =
        _: host:
        builtins.trace "placed-builder ${host}" (
          builtins.listToAttrs (
            builtins.genList (i: {
              name = key i;
              value.decls.at = i;
            }) k
          )
        );
      ev =
        shipped.eval { parseParent = _: "h"; }
          {
            imports = _: _: [ ];
            children = _: _: { };
            marks = _: _: [ ];
            at = s: id: (s.node id).decls.at;
          }
          (
            shipped.mkRoots {
              parentGraph = shipped.graph.node "h";
              decls.h = { };
              kindById.h = "host";
              kinds = shipped.mkKinds [
                (shipped.mkKind { } "job")
                (shipped.mkKind {
                  below = [ "job" ];
                  spawns.job = {
                    produced = "job";
                    inherit builder;
                  };
                } "host")
              ];
            }
          );
    in
    builtins.foldl' (a: i: a + ev.get (key i) "at") 0 (builtins.genList (i: i) k);
  # Force only the first lookup. A reader chain must not make the index replay the fleet per link.
  claimsCost =
    chain: n:
    let
      name = i: "h${toString (i + 1000)}";
      hosts = builtins.genList name n;
      numbers = builtins.listToAttrs (
        builtins.genList (i: {
          name = name i;
          value = i;
        }) n
      );
      all = v: builtins.mapAttrs (_: _: v) numbers;
      builder =
        h: id:
        let
          i = numbers.${id};
        in
        {
          "k${toString i}".decls.at = 1;
        }
        // (
          if chain && i > 0 then
            {
              "seen-${toString i}-${toString (h.node "k${toString (i - 1)}").decls.at}" = { };
            }
          else
            { }
        );
      ev =
        shipped.eval { }
          {
            marks = _: _: [ ];
            imports = _: _: [ ];
            children = _: _: { };
            at = self: id: (self.node id).decls.at;
          }
          (
            shipped.mkRoots {
              parentGraph = shipped.graph.nodes hosts;
              decls = all { };
              kindById = all "host";
              kinds = shipped.mkKinds [
                (shipped.mkKind { } "job")
                (shipped.mkKind {
                  below = [ "job" ];
                  spawns.job = {
                    produced = "job";
                    inherit builder;
                  };
                } "host")
              ];
            }
          );
    in
    if chain then (builtins.tryEval (ev.get "k0" "at")).success else ev.get "k0" "at";

  twoDerivedLiterals =
    n:
    let
      progLib = import "${libSrc}/program.nix" { inherit prelude; };
      lmLib = import "${libSrc}/least-model.nix" { inherit prelude; };
      prog = progLib.mkProgram (
        [ { head = "t0"; } ]
        ++ builtins.genList (i: { head = "e${toString (i + 1)}"; }) (n - 1)
        ++ builtins.genList (i: {
          head = "t${toString (i + 1)}";
          pos = [
            "e${toString (i + 1)}"
            "t${toString i}"
          ];
        }) (n - 1)
      );
      res = lmLib.leastModel { } prog;
    in
    builtins.length (builtins.attrNames res.derived);

  sharedWatchChain =
    n:
    let
      progLib = import "${libSrc}/program.nix" { inherit prelude; };
      lmLib = import "${libSrc}/least-model.nix" { inherit prelude; };
      prog = progLib.mkProgram (
        [ { head = "c0"; } ]
        ++ builtins.genList (i: {
          head = "c${toString (i + 1)}";
          pos = [ "c${toString i}" ];
        }) n
        ++ [
          {
            head = "w";
            pos = [ "c${toString n}" ];
          }
        ]
        ++ builtins.genList (i: {
          head = "h${toString i}";
          pos = [
            "c${toString i}"
            "w"
          ];
        }) n
      );
      res = lmLib.leastModel { } prog;
    in
    builtins.length (builtins.attrNames res.derived);

  family16 =
    fam:
    let
      progLib = import "${libSrc}/program.nix" { inherit prelude; };
      lmLib = import "${libSrc}/least-model.nix" { inherit prelude; };
      n = 16;
      prog =
        if fam == "mostly-facts" then
          progLib.mkProgram (
            builtins.genList (i: { head = "f${toString i}"; }) (n - 1)
            ++ [
              {
                head = "conj";
                pos = [
                  "f0"
                  "f1"
                ];
              }
            ]
          )
        else if fam == "all-in-one-round" then
          progLib.mkProgram (
            [
              { head = "a"; }
              { head = "b"; }
            ]
            ++ builtins.genList (i: {
              head = "s${toString i}";
              pos = [
                "a"
                "b"
              ];
            }) n
          )
        else if fam == "four-lit-wait" then
          progLib.mkProgram (
            [
              { head = "c0"; }
              {
                head = "c1";
                pos = [ "c0" ];
              }
              {
                head = "c2";
                pos = [ "c1" ];
              }
              {
                head = "c3";
                pos = [ "c2" ];
              }
            ]
            ++ builtins.genList (i: {
              head = "h${toString i}";
              pos = [
                "c0"
                "c1"
                "c2"
                "c3"
              ];
            }) n
          )
        else
          let
            m = n / 2;
          in
          progLib.mkProgram (
            [ { head = "t0"; } ]
            ++ builtins.genList (i: { head = "e${toString (i + 1)}"; }) m
            ++ builtins.genList (i: {
              head = "t${toString (i + 1)}";
              pos = [
                "e${toString (i + 1)}"
                "t${toString i}"
              ];
            }) m
          );
      res = lmLib.leastModel { } prog;
    in
    builtins.length (builtins.attrNames res.derived);
in
if builtins.substring 0 7 arm == "placed-" then
  placedCost (builtins.fromJSON (builtins.substring 7 (builtins.stringLength arm) arm))
else if builtins.substring 0 7 arm == "claims-" then
  let
    parts = builtins.match "claims-(plain|chain)-([0-9]+)" arm;
  in
  claimsCost (builtins.head parts == "chain") (builtins.fromJSON (builtins.elemAt parts 1))
else if builtins.substring 0 6 arm == "visit-" then
  (import retainedSrc shipped).${builtins.substring 6 (builtins.stringLength arm) arm}
else if arm == "lrp2" then
  lrp2 (builtins.div 1 0)
else if arm == "lrp2-ctl" then
  # LATEREAD-CTL for cell 2: the same wiring with a total late step — answers 3 at both
  # revisions, so a harness that fails everything cannot masquerade as the gate. Also the
  # fixture the `hctl2` arm re-evaluates against the mis-seeded ladder.
  lrp2 7
else if arm == "undemerr" then
  undemerr
else if arm == "f1-trace" then
  f1 0 (builtins.trace "F1-PROBE" 5) 2
else if arm == "f1-trace-ctl" then
  f1 0 (builtins.trace "F1-PROBE" 5) 5
else if arm == "f1-div" then
  f1 0 (1 / 0) 2
else if arm == "f1-div-ctl" then
  f1 0 (1 / 0) 5
else if arm == "f1-within" then
  # The trace-channel positive control: the same fixture with the probe moved to the level-2
  # entry — AT `f(m)`, inside the domain, demanded by the walked program itself — so the
  # F1-PROBE channel is proven live in the same runner run whatever the trace arms read. Exactly
  # one firing, invariant across the clamp floor (the floor withdraws only below-domain reads).
  f1 1 (builtins.trace "F1-PROBE" 5) 2
else if arm == "egb" then
  egb
else if arm == "egb-ctl-noz" then
  egbCtlNoz
else if arm == "egb-ctl-plain" then
  egbCtlPlain
else if arm == "egb-mask" then
  egbMask
else if arm == "nta-cyc" then
  (ntaCyc ntaByN evalLib.eval).get "h" "n"
else if arm == "nta-cyc-dbg" then
  (ntaCyc ntaByN evalLib.evalDebug).get "h" "n"
else if arm == "nta-cyc-ctl" then
  (ntaCyc ntaConst evalLib.eval).get "h" "n"
else if arm == "nta-memo" then
  ntaMemo
else if arm == "once-d1-record" then
  once 1 true false
else if arm == "once-d1-id" then
  once 1 false false
else if arm == "once-d1-ctl" then
  once 1 true true
else if arm == "once-d2-record" then
  once 2 true false
else if arm == "once-d2-id" then
  once 2 false false
else if arm == "once-d2-ctl" then
  once 2 true true
else if arm == "hostat-once" then
  (onceEval 1).get "h" "viaHost"
else if arm == "hostat-once-ctl" then
  (onceEval 1).get "h" "viaHostCtl"
else if arm == "chain-ids-6" then
  chain "ids" 6
else if arm == "chain-ids-12" then
  chain "ids" 12
else if arm == "chain-byid-6" then
  chain "byid" 6
else if arm == "chain-byid-12" then
  chain "byid" 12
else if arm == "chain-record-6" then
  chain "record" 6
else if arm == "chain-record-12" then
  chain "record" 12
else if arm == "registry-door-100" then
  doorCost 100
else if arm == "registry-door-400" then
  doorCost 400
else if arm == "child-cost-100" then
  childCost 100
else if arm == "child-cost-400" then
  childCost 400
else if arm == "nta-read-cost-100" then
  ntaReadCost 100
else if arm == "nta-read-cost-400" then
  ntaReadCost 400
else if arm == "walk-cost-100" then
  walkCost 100
else if arm == "walk-cost-400" then
  walkCost 400
else if arm == "walk-chain-16" then
  walkChainCost 16
else if arm == "walk-chain-32" then
  walkChainCost 32
else if arm == "walk-chain-64" then
  walkChainCost 64
else if arm == "walk-diamond-3" then
  walkDiamondCost 3
else if arm == "walk-diamond-6" then
  walkDiamondCost 6
else if arm == "walk-diamond-9" then
  walkDiamondCost 9
else if arm == "mixed-spawn-tail-100" then
  mixedSpawnTailCost 100
else if arm == "mixed-spawn-tail-400" then
  mixedSpawnTailCost 400
else if arm == "walk-spawn-comb-e1-4" then
  walkSpawnDeepRootCost 4 16 true
else if arm == "walk-spawn-comb-e0-4" then
  walkSpawnDeepRootCost 4 16 false
else if arm == "walk-spawn-comb-e1-16" then
  walkSpawnDeepRootCost 16 16 true
else if arm == "walk-spawn-comb-e0-16" then
  walkSpawnDeepRootCost 16 16 false
else if arm == "walk-spawn-comb-e1-32" then
  walkSpawnDeepRootCost 32 16 true
else if arm == "walk-spawn-comb-e0-32" then
  walkSpawnDeepRootCost 32 16 false
else if arm == "walk-nta-spine-e1-16" then
  walkSpineDeepRootCost "nta" 16 true
else if arm == "walk-nta-spine-e0-16" then
  walkSpineDeepRootCost "nta" 16 false
else if arm == "walk-nta-spine-e1-64" then
  walkSpineDeepRootCost "nta" 64 true
else if arm == "walk-nta-spine-e0-64" then
  walkSpineDeepRootCost "nta" 64 false
else if arm == "walk-nta-spine-e1-128" then
  walkSpineDeepRootCost "nta" 128 true
else if arm == "walk-nta-spine-e0-128" then
  walkSpineDeepRootCost "nta" 128 false
else if arm == "walk-mixed-spine-e1-16" then
  walkSpineDeepRootCost "mixed" 16 true
else if arm == "walk-mixed-spine-e0-16" then
  walkSpineDeepRootCost "mixed" 16 false
else if arm == "walk-mixed-spine-e1-32" then
  walkSpineDeepRootCost "mixed" 32 true
else if arm == "walk-mixed-spine-e0-32" then
  walkSpineDeepRootCost "mixed" 32 false
else if arm == "walk-mixed-spine-e1-64" then
  walkSpineDeepRootCost "mixed" 64 true
else if arm == "walk-mixed-spine-e0-64" then
  walkSpineDeepRootCost "mixed" 64 false
else if arm == "claim-group-100" then
  claimGroup 100
else if arm == "claim-group-400" then
  claimGroup 400
else if arm == "claim-group-1600" then
  claimGroup 1600
else if arm == "deep-fold-100" then
  deepCost "fold" 100
else if arm == "deep-fold-400" then
  deepCost "fold" 400
else if arm == "deep-fold-1600" then
  deepCost "fold" 1600
else if arm == "deep-foldl-100" then
  deepCost "foldl" 100
else if arm == "deep-foldl-400" then
  deepCost "foldl" 400
else if arm == "deep-foldl-1600" then
  deepCost "foldl" 1600
else if arm == "deep-filter-100" then
  deepCost "filter" 100
else if arm == "deep-filter-400" then
  deepCost "filter" 400
else if arm == "deep-filter-1600" then
  deepCost "filter" 1600
else if arm == "set-fold-100" then
  setCost "fold" 100
else if arm == "set-fold-400" then
  setCost "fold" 400
else if arm == "set-fold-1600" then
  setCost "fold" 1600
else if arm == "set-scan-100" then
  setCost "scan" 100
else if arm == "set-scan-400" then
  setCost "scan" 400
else if arm == "set-scan-1600" then
  setCost "scan" 1600
else if arm == "set-attrs-fold-100" then
  setAttrsCost "fold" 100
else if arm == "set-attrs-fold-400" then
  setAttrsCost "fold" 400
else if arm == "set-attrs-fold-1600" then
  setAttrsCost "fold" 1600
else if arm == "set-attrs-unique-100" then
  setAttrsCost "unique" 100
else if arm == "set-attrs-unique-400" then
  setAttrsCost "unique" 400
else if arm == "set-attrs-unique-1600" then
  setAttrsCost "unique" 1600
else if arm == "set-one-fold-100" then
  setOneCost 100
else if arm == "set-one-fold-400" then
  setOneCost 400
else if arm == "set-one-fold-1600" then
  setOneCost 1600
else if arm == "same-twins-100" then
  sameTwinsCost 100
else if arm == "same-twins-400" then
  sameTwinsCost 400
else if arm == "same-twins-1600" then
  sameTwinsCost 1600
else if arm == "mint-disjoint-100" then
  mintDisjointCost "fold" 100
else if arm == "mint-disjoint-400" then
  mintDisjointCost "fold" 400
else if arm == "mint-disjoint-1600" then
  mintDisjointCost "fold" 1600
else if arm == "mint-disjoint-scan-100" then
  mintDisjointCost "scan" 100
else if arm == "mint-disjoint-scan-400" then
  mintDisjointCost "scan" 400
else if arm == "two-derived-literals-64" then
  twoDerivedLiterals 64
else if arm == "two-derived-literals-256" then
  twoDerivedLiterals 256
else if arm == "shared-watch-chain-10000" then
  sharedWatchChain 10000
else if arm == "mostly-facts-16" then
  family16 "mostly-facts"
else if arm == "all-in-one-round-16" then
  family16 "all-in-one-round"
else if arm == "four-lit-wait-16" then
  family16 "four-lit-wait"
else if arm == "deep-chain-16" then
  family16 "deep-chain"
else if arm == "mint-disjoint-scan-1600" then
  mintDisjointCost "scan" 1600
else if arm == "mint-cyclic" then
  mintCyclic
else if arm == "mint-hello-single" then
  mintHelloSingle
else if arm == "mint-nested-stdenv-fod-collapse" then
  mintNestedStdenvFodCollapse
else if arm == "mint-hello-beside-nested-fod-collapse" then
  mintHelloBesideNestedFodCollapse
else if arm == "mint-hello-beside-bare-fod-collapse" then
  mintHelloBesideBareFodCollapse
else if arm == "mint-hello-beside-deep-fod-collapse" then
  mintHelloBesideDeepFodCollapse
else if arm == "mint-hello-beside-string-ctx-collapse" then
  mintHelloBesideStringCtxCollapse
else if arm == "mint-shared-emitters-2" then
  mintSharedEmitters 2 20
else if arm == "mint-shared-emitters-50" then
  mintSharedEmitters 50 20
else if arm == "mint-shared-emitters-200" then
  mintSharedEmitters 200 20
else if arm == "mint-shared-keys-50" then
  mintSharedKeys 10 50
else if arm == "mint-shared-keys-200" then
  mintSharedKeys 10 200
else if arm == "mint-shared-keys-400" then
  mintSharedKeys 10 400
else
  throw "tests-process-cells: unknown arm '${arm}'"
