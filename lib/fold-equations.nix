# THE COLD FOLD — a validated schedule's equations bound to the demand fixpoint, sealed as one
# context.
#
# This entry is the evaluator's CALLER and holds no fixpoint of its own: the equations' compute
# functions become the attribute set `eval` folds, and what the entry adds around it is the sealing —
# the topology accessor the graph and plane consumers read, the trace derived over it, and the
# schedule that validated the grammar.
#
# THEORY. Knuth (1968), "Semantics of Context-Free Languages", gives the semantic equations and the
# dependency schedule over them; Vogt, Swierstra & Kuiper (1989), "Higher Order Attribute Grammars",
# give the node-spawning attributes that make the node set itself demand-driven, which is why the
# accessor's node list is read off the evaluator after materialization rather than off the roots.
#
# THE SCHEDULE ARRIVES VALIDATED AND IS NOT BUILT HERE. The circularity test and the stratum assert
# belong to the scheduler that constructs the schedule, and this entry's whole obligation to that
# gate is to force it where a caller can see the throw.
#
# ONE SEAL FOR A COLD FOLD AND A REUSING ONE. Handed a prior evaluation and the decision over it,
# the entry passes both to the evaluator, as `eval` takes them, and seals the evaluation that ran
# with the same expressions it seals a cold one with. So the accessor, the relation and the trace a
# reusing caller is handed have this one construction site, and a caller re-deriving any of them
# would be a second.
#
# AND THE EQUATIONS COME OFF THE SCHEDULE RATHER THAN ARRIVING BESIDE IT. A second `equations`
# formal would admit a caller pairing a schedule with equations it was NOT built from: the seal would
# carry a schedule nobody folded, and the gate would have validated a grammar the fold never ran.
# Reading them off the schedule makes that pair inexpressible rather than forbidden — there is no
# second argument for the first to disagree with.
{
  prelude,
  evalModule,
  requireScope,
  requireDeclaredDependencies,
  key,
}:
# `foldEquations { settings?; prior?; decision?; } { scope; parseParent; schedule; declaredDependencies; }`
# (R7): the one option leaves to a closed set first, and the four operands stay ONE
# open record — R7 (a): the scope is the subject, and the schedule, the parent reading and the
# declared relation are three configuration operands with no order among them a caller could read
# off the call. The record is guarded against the options step, so `settings` given on it is refused
# by name rather than dropped.
let
  nonSetDecls = import ./non-set-decls.nix;
in
builtins.mapAttrs (import ./door.nix { inherit prelude; }).chained {
  foldEquations =
    {
      scope,
      parseParent,
      schedule,
      # REQUIRED AND TOTAL, with no default. A defaulted relation would make the ABSENCE of a
      # declaration mean something, and what it meant would be the strongest claim available —
      # this node depends on nothing — awarded to the caller who said nothing at all. The
      # neighbouring decision fields are required for the same reason; absence is a decision, so
      # the caller makes it and says so.
      #
      # AND IT IS THE VALUE `gen-graph.mkDeclaredEdges` RETURNS, not a bare relation. A contract
      # enforced inside the fold that reads the relation is bypassed by any caller who
      # hand-assembles the context, and callers do exactly that — so what the contract is carried by
      # is a TYPE, minted where the relation is constructed and admitted here by name.
      declaredDependencies,
      settings ? { },
      # A reusing fold: the prior evaluation and the decision over it, given together or not at
      # all, as `evalWarm` requires them — an evaluation that means to reuse says which prior it
      # reuses from and which decision authorises it. The seal below is the same either way.
      prior ? null,
      decision ? null,
    }:
    let
      equations = schedule.equations;
      attributes = prelude.mapAttrs (_: eq: eq.compute) equations;
      # The guards are forced here rather than left to `eval`, so the entry this caller named is the
      # entry the message names. Both are forced at the tail below; `checkedDeclared` needs the
      # forcing because nothing else on the entry's own path demands it — the accessor's union and
      # the evaluator's seam binding are both consumed lazily, so a caller handing an uncontracted
      # relation would otherwise learn of it at a first attribute read, under the delegate's name.
      checked = requireScope "foldEquations" scope;
      checkedDeclared = requireDeclaredDependencies "foldEquations" declaredDependencies;
      # The relation as a function of a node — `mkDeclaredEdges`' own accessor, taken once, so this
      # entry and the evaluator it delegates to read the relation through one definition.
      declaredRelation = checkedDeclared.dependencies;
      # The plane re-exports the node map under its established name. That is OUTPUT data, not an
      # entry formal, so the input-type ruling does not reach it — and a consumer that hands this
      # half back to an evaluator is refused by name rather than served silently.
      #
      # ★ AND THE WHOLE RECORD IS SEALED BESIDE IT, as `scope` — which is what makes that refusal a
      # REDIRECTION rather than a dead end. A consumer that must CALL an evaluator, as the warm
      # plane does, needs the declared vertex order and the kind registry; neither is recoverable
      # from the node map, and neither is carried by any other sealed field. Publishing only the
      # half left that consumer refused by name with nowhere to be sent, so the seal published a
      # surface the interface's own consumer could not be written against.
      roots = checked.nodes;
      # The declared relation travels DOWN into the evaluator as well as into the seal. The contract
      # is a FIRING check and the firings happen inside the demand fixpoint, so a relation held here
      # and not there would be a declaration nothing consults — the dead declared surface ADR-0008
      # retires. This entry's formal is required and total, so every fold reached through it arms
      # the `self.node` seam guard; an evaluator reached directly is not under this contract and
      # says so by receiving no relation at all.
      args = {
        scope = checked;
        inherit attributes parseParent;
        # The VALIDATED value, not the formal — `inherit declaredDependencies` would hand the
        # delegate the very thing this entry's guard exists to reject, the guard having run and
        # passed its input on anyway. `scope = checked` two lines up is the same move.
        declaredDependencies = checkedDeclared;
      };
      ev = evalModule.cores.eval (
        if prior == null && decision == null then
          args
        else if prior == null || decision == null then
          throw "gen-scope.foldEquations: `prior` and `decision` are given together or not at all; received only `${
            if prior == null then "decision" else "prior"
          }`"
        else
          args // { inherit prior decision; }
      ); # demand fixpoint (delegate)

      nodeIds = prelude.attrNames ev.allNodes; # includes NTA-spawned children

      # ── THE GROWTH QUOTIENT ──
      # A grown node (one the roots do not carry: an `nta` or `spawns` child) is part of its host's
      # value — Vogt, Swierstra & Kuiper 1989 §3: the tree an NTA expands is the value of an attribute
      # of the host — so the reuse relation takes the host together with everything grown below it as
      # ONE unit, keyed by the registered node at its top. Inside a unit, reads cross in both directions
      # (a child's seed reads its host; a host reads its child through `getNta`), so the node
      # coarsening of those reads is cyclic though the attribute instances are not. For listed targets the
      # relation points up within a unit. An unlisted target stays external, so a host declaring its
      # on-demand child and that child's upward edge can form a cycle even within one unit.
      # The quotient itself can be cyclic where the attribute instances are not: a host that reads a
      # node which reads the host's own grown child. No node-level relation is both sound and acyclic
      # there, because an edit at either registered end moves the other, so the relation carries the
      # cycle and an acyclic consumer refuses it by name instead of serving a stale value.
      #
      # A grown node's host is its identifier's outer coordinate for an `nta` child (no record is
      # resolved, so a depth-d chain resolves no ancestor) and its stamped `parent` for a spawned one;
      # `spawnFrom` refuses a spawned key that decodes, so the two never meet.
      keyOf = key.attrKey "foldEquations";
      parentOf =
        id:
        let
          t = evalModule.decodeNta id;
        in
        if t != null then t.host else (ev.node id).parent;
      rooted = prelude.listToAttrs (
        map (id: {
          name = keyOf id;
          value = if roots ? ${id} then id else rooted.${keyOf (parentOf id)};
        }) nodeIds
      );
      # A valid on-demand source can be absent from the index. Only follow the source's hosts:
      # a declared target may not exist yet.
      same =
        a:
        let
          sourceRoot = id: rooted.${keyOf id} or (sourceRoot (parentOf id));
          top = sourceRoot a;
        in
        b: (rooted.${keyOf b} or b) == top;
      # What a member's value can read inside its unit: the members it declares, and the host whose
      # evaluation stamped its record. The host's undeclared structural edge to a grown child is not
      # one of them: an armed reader hands the host the record its own evaluation built.
      inbound =
        id:
        builtins.filter (same id) (declaredRelation id)
        ++ (if !(roots ? ${id}) then [ (parentOf id) ] else [ ]);
      # The members a node reaches by declaring one inside its unit, closed under those members' own
      # inbound edges. A node's own host chain is not followed from the node itself: the host edge
      # already carries it.
      reached =
        local: declared:
        map (e: e.key) (
          builtins.genericClosure {
            startSet = map (t: { key = t; }) (builtins.filter local declared);
            operator = e: map (t: { key = t; }) (inbound e.key);
          }
        );
      # The edges a member's reach takes out of its unit.
      outer =
        id:
        let
          local = same id;
        in
        builtins.filter (t: !(local t)) (ev.structuralEdges id ++ declaredRelation id);
      accessor = {
        nodes = nodeIds;
        # ── THE UNION THE STALENESS CONE IS TAKEN OVER, AND THE ONE PLACE IT IS NORMALIZED ──
        # This field and `declaredDependencies` used to be the same value under two names. They are
        # two relations and ADR-0008 rules them two fields, so the alias was the ruling unmade: the
        # gate reads the CONTRACTED declared relation, and a consumer computing reuse reads the
        # relation the substrate actually induces. Only the second admits the structural half.
        #
        # THE DECLARED HALF ALONE IS UNSOUND BY CONSTRUCTION, which is why this is a union and not a
        # choice. A parent reaches its children's decls and evaluated attributes through a SELF-READ
        # — the parent's value is a function of the child's — so a parent whose child changed is
        # stale whether or not its author wrote the edge down. That self-read is the ordinary shape
        # of an inherited attribute (Knuth 1968), and nothing at the authoring surface is obliged to
        # mirror it.
        #
        # THE TWO HALVES ARE DIRECTION-COMPATIBLE, and getting this backwards would invert the cone
        # silently. The declared half is consumer->producer (it must over-declare, soundness (c));
        # the structural projection is parent->child. By the self-read above the parent IS the
        # consumer and the child IS the producer, so the two agree and `++` unions like-directed
        # relations rather than mixing a relation with its converse. That holds for a REGISTERED
        # child. A GROWN child runs the other way: its record is a function of its host's evaluation
        # (an `nta` seed is a sub-value of a host attribute; a spawn builder reads through the host's
        # handle), so the producer is the host and the edge is child->host. The host's structural
        # edge to a grown child is dropped, since an armed reader hands the host the record its own
        # evaluation built, and reads inside a growth unit are carried as reach (below).
        #
        # THE NORMALIZATION IS PART OF THE RELATION'S IDENTITY, NOT AN IMPLEMENTATION DETAIL. A
        # reuse layer compares the deps it recorded against the deps it is handed, as LISTS — same
        # members, same multiplicity, same order — and a consumer's accessor already dedups what it
        # receives. Under the alias the asymmetry was invisible because a declared relation carries
        # no duplicates; the union introduces them the moment a node is both declared and a child,
        # and the two sides then disagree for exactly those nodes, permanently and silently.
        # `prelude.unique` settles both halves in one call: dedup is what is REQUIRED, and its
        # first-occurrence order is deterministic, so a canonical order arrives free rather than
        # needing a sort. A consumer's own dedup becomes idempotent rather than corrective.
        #
        # ONE CONSTRUCTION SITE IS WHAT MAKES THE ORDER HALF FREE. The trace below derives from this
        # field, so what the seal records and what a consumer is handed are the same list because
        # they are the same expression — not because both ends sort. Order could diverge only if
        # each end re-derived the union independently, and there is nowhere here for a second
        # derivation to live.
        #
        # STRICTNESS, STATED BECAUSE THIS STOPPED BEING A RE-BINDING: reading this forces the
        # structural partition and, through the projection's membership authority, the evaluated
        # node set. Both are already forced by `nodeIds` above for any caller that reads the trace.
        # The projection forces no resolutional attribute.
        # Per member, not per unit: a grown member depends on its host, and every member depends on
        # the edges out of its unit that it, or a member it reaches by a declared in-unit read, names.
        # So an edit outside the unit dirties only the members whose reads reach it, and an edit at
        # the top dirties the members grown below it. A node that declares nothing answers its host
        # edge and its registered children, with no unit lookup.
        dependencies =
          id:
          let
            declared = declaredRelation id;
            # A structural edge names a registered node (selection) or a node grown from this one,
            # which is in this unit; only the first leaves it.
            registered = builtins.filter (c: roots ? ${c}) (ev.structuralEdges id);
            up = if !(roots ? ${id}) then [ (parentOf id) ] else [ ];
          in
          if declared == [ ] then
            up ++ registered
          else
            let
              local = same id;
            in
            prelude.unique (
              up
              ++ registered
              ++ builtins.filter (t: !(local t)) declared
              ++ prelude.concatMap outer (reached local declared)
            );
        parent = id: parseParent id;
        # A node's declarations, interpreted: an absent field answers `{ }`, and a `decls` that is
        # not an attribute set is refused by name rather than served (`non-set-decls.nix`).
        nodeData =
          id:
          let
            d = (ev.node id).decls or { };
          in
          if builtins.isAttrs d then d else throw (nonSetDecls "nodeData" id d);
        # ── THE GUARDED TRACE LOOKUP ──
        # `trace.<id>` selection on a MISSING id is the interpreter's own `attribute missing`
        # abort — uncatchable by `tryEval`, naming neither the id nor the relation — and attribute
        # selection is not interceptable, so the refusal cannot live on the sealed attrset itself.
        # The trace covers listed ids only. `dependencies` also serves valid on-demand sources
        # and leaves an invalid source to the evaluator's named refusal (ADR-0025 item 1). Present
        # ids answer the sealed `trace` entry unchanged — one derivation site — and
        # `trace.<id> or default` remains the caller-side opt-out (ordinary selection).
        #
        # **`gen-resolve`'s `why` RETIRED INTO THIS SEAL, and it is a retirement rather than a
        # residue.** The retired export was `why :: ResolveCtx -> { id; attr } -> [Dep]`, the
        # concatMap product of two reads that are BOTH this seal's own fields —
        # `trace.<id>.deps` and `equations.<attr>.readsAttrs`. It consulted nothing gen-resolve
        # owned; it was already a query over this engine's trace, and no successor export is
        # owed here. Owner-ratified 2026-08-25.
        #
        # **THE OR-GUARD IS PART OF THE OBLIGATION, NOT A STYLE CHOICE.** The ratification's
        # standing term is that any wording carries the guard IN the expression. Measured, two
        # arms one run: `tryEval` on an unguarded `trace.<ghost>.deps` exits 1 with `attribute
        # 'ghost' missing` raised THROUGH `tryEval` — the abort is not contained; the same read
        # as `(trace.<ghost> or { deps = [ ]; }).deps` answers `{ success = true; value = [ ];
        # }`. An expression written without the guard moves a live uncatchable abort into
        # whatever consumes it.
        #
        # **THE SURVIVING SPELLINGS ARE TWO, AND THEY ANSWER DIFFERENT QUESTIONS.**
        # `accessor.trace <id>` refuses a missing id BY NAME and catchably — the right form when
        # a missing id is an error. The caller-side `trace.<id> or default` answers the default
        # — the form `why` needed, because an id the fold never saw answers the EMPTY RELATION
        # rather than aborting. Both are pinned as cells; neither supersedes the other. ★ Note
        # the tension with this repository's standing wiring-record rule, which calls the
        # defaulting read one of two wrong reflexive reads because it erases *never-recorded*
        # from *recorded-empty*: for `why` that erasure was DELIBERATE and correct, because the
        # empty relation is the right answer for both.
        #
        # **`readsAttrs` IS THE CALLER'S FIELD, NOT THIS SEAL'S.** It appears in no `lib/` file
        # here; it arrives on the equations a caller supplies. Its guard is owed by whoever
        # writes the expression, on the same terms as the trace guard.
        #
        # **THEORY, because the ratification rests on it.** `why(id, attr)` is the edge set of
        # `connect (vertices (deps id)) (vertices (reads attr))` — this substrate's own Mokhov
        # algebra, verified equivalent on 9 cells over 3 fixtures at two revisions,
        # byte-identical including pair order. It is a product in the algebra the engine already
        # publishes, not an ad-hoc loop.
        #
        # ANCHOR: R10.1-RIDER-WHY-ORGUARD
        trace =
          id:
          # `trace` is keyed by the id's text: an id carrying store-path string context names no
          # attribute.
          trace.${key.attrKey "trace" id}
          or (throw "gen-scope: no trace for node '${id}' — node not reachable from roots");
      };
      # The trace's deps are DERIVED — read off the accessor's dependency relation, which is the
      # normalized union above and NOT the declared relation the gate runs over. Those were one
      # graph while `dependencies` aliased `declaredDependencies`, and separating them is the whole
      # of ADR-0008's two-field ruling made physical: the gate keeps its contracted relation at the
      # field of that name, and the trace follows the relation a reuse decision must actually be
      # sound over. Nothing declares a read set beside the rule, because a declared read set does
      # not exist to declare: the body IS the read set (Van Gelder 1991 Def 3.3 and §8; Sagiv 1990
      # printed 664; Vogt 1989 Def 3.5 p. 139). The projection that used to stand between these two
      # lines duplicated a truth the relation already held.
      trace = prelude.listToAttrs (
        prelude.map (id: {
          name = id;
          value = {
            deps = accessor.dependencies id; # derived from the normalized union, by construction
            hash = null; # a reuse layer across evaluations is what would populate this
          };
        }) nodeIds
      );
    in
    # Force the schedule HERE: the gate and the stratum assert live inside the scheduler's
    # `if bad then throw else {…}`, so a caller handing an invalid grammar is refused at this entry
    # rather than lazily on a first attribute read. Binding the equations off the schedule does NOT
    # subsume this — that binding is consumed lazily, through `attributes`, which nothing forces
    # until an attribute is demanded. The declared relation's guard is forced beside it for the same
    # reason and to WHNF only: the constructor already deep-forced the relation, so a second deep
    # force here would re-pay a cost the contract charges once.
    builtins.seq checkedDeclared (
      builtins.seq schedule {
        inherit
          accessor
          equations
          parseParent
          roots
          schedule
          settings
          trace
          # The evaluator's attribute set, sealed alongside the equations it projects: what a
          # re-evaluation needs is the attribute functions, and deriving them inside the plane would
          # hand it a vocabulary belonging to the authoring surface.
          attributes
          ;
        eval = ev;
        # The validated record, NOT the formal. `inherit scope` would seal the raw argument and hand
        # a consumer back the very thing `requireScope` exists to reject — the guard would have run
        # and published its input anyway. `checked` is the value that passed it.
        scope = checked;
        # ★ AND THE DECLARED RELATION IS SEALED AS THE CONTRACTED VALUE, not as the projected
        # function, for the redirection reason `roots` gives above. This entry now REFUSES a bare
        # relation; a seal publishing one would hand a consumer a value the entry it must call back
        # into cannot accept — refused by name with nowhere to be sent. Sealed as the minted value it
        # round-trips: what a gate reads is `declaredDependencies.dependencies <id>`, and what a
        # re-evaluation passes back is the field itself.
        declaredDependencies = checkedDeclared;
      }
    );
}
