# THE MINTING ENTRY — one staged run over the passes the emitters declared, resolving relatum
# IDENTIFIERS against a frozen set of identities that only strictly earlier passes could have put
# there.
#
# It takes a fixed emitter list and the schema stratum's already-evaluated output, and it returns the
# scope graph those emitters describe: a node map keyed by identifier, one labelled edge per relatum,
# the number of strata the run walked, and the driver's leftover partition carried through. It takes
# neither the identity authority nor a frozen set from its caller — the first is injected by
# `lib/default.nix` and the second is built here.
#
# THEORY — WHY A PASS IS A STRATUM AND WHY THE SET IS FROZEN. Apt, Blair & Walker (1988), "Towards a
# Theory of Declarative Knowledge", in Minker (ed.), pp. 89-148, build the standard model of a
# stratified program one stratum at a time, each reaching its own fixed point before the next begins
# (printed p. 108). A minting pass is that stratum: when pass N runs, every earlier pass has finished
# and the identities it settled are closed. ADR-0016 ruling 7 is the consequence a reader feels — a
# cycle among minted nodes is INEXPRESSIBLE, because writing one would require a pass to see its own
# output, and a pass resolves only against what strictly earlier passes settled.
#
# ── THE THREE VOCABULARIES, KEPT APART ──
# ADR-0016 ruling 5 separates them and this file never merges them:
#
#   IDENTIFIER  a string, the scope graph's own vertex name. It keys the node map, it is what an edge
#               endpoint names, and it is what an emitter writes when it names a relatum. The root
#               has one and has no identity, which is why naming the root as a relatum does not
#               resolve.
#   IDENTITY    the authority's output, `"<kind>:" + digest`. Minted once per identifier, by
#               `hashIdentity` and by nothing here — ruling 5's ONE minting authority is a fact of
#               the dataflow rather than a convention, because this module has no second derivation
#               and no library of its own to reach for.
#   LABEL       a relatum's role in the relation. ADR-0016 ruling 4 makes the label set key the
#               identity; ADR-0024 as amended makes the same string the token an incident edge
#               carries. One vocabulary, so choosing a label is choosing a traversal token.
#
# ★★ THE IDENTITY KEY SET IS THE RELATUM LABELS PLUS THE NODE'S OWN IDENTIFIER, AND THE SECOND HALF
# IS FORCED RATHER THAN CHOSEN. Ruling 4 gives the binding case whole — "a kind whose identity keys
# are its relatum labels and whose values are the relata's identities" — and the authority refuses a
# preimage with NO keys by name ("identity: zero identity keys"), on the ground that a binding
# relates at least one relatum. **But not every vertex of a scope graph is a binding.** An entity
# emitter with no relata is admissible, is what most of a real emitter set consists of, and under the
# relatum-labels-only reading it has no identity to mint at all — while a relatum-free node that
# other emitters name as a relatum must have one to resolve to. So some key is owed. The readings
# this file weighed are refused with their reasons, so neither is re-proposed:
#
#   · KEY THE CONTENT. Refused because it is the one thing the staged construction forbids: a later
#     pass CONTRIBUTES content to an already-minted identity, so an identity that moved when content
#     arrived would re-mint on every contribution. Identity is content-independent, which is exactly
#     what lets two emitters of one relation reach ONE node.
#   · KEY THE KIND ALONE. Total, and refused on ADR-0016's own ground for the zero-relatum binding:
#     it "would collapse every zero-relatum binding of a kind onto sha256(<kind>) — one node,
#     silently". Two distinct declared hosts would share an identity and a relation minted over
#     either would mint the same one, which makes the identifier→identity map many-to-one and takes
#     the information out of resolution — the map's whole job.
#
# ⇒ the node's own identifier joins the key set under the reserved label below. The one property
# ruling 4 states about VALUES is untouched: every relatum's value here is the relatum's resolved
# IDENTITY and never its identifier, because hashing a relatum's declared name would make one node's
# identity a function of another's spelling. The reserved label is a declared-data key beside relatum
# keys, which is the shape the ecosystem's entity minters already ship. A relatum whose label IS the
# reserved one collides, and the authority refuses that by name as a duplicate identity key.
#
# ── ONE REFUSAL FOR RESOLUTION, ONE FOR MERGE, AND THEY ARE DIFFERENT IN KIND ──
# An identifier that does not resolve is refused at MINT time and names the relatum, the label, the
# kind being minted and the emitting pass. Three failures reach it — a same-pass relatum (the node is
# not in the set, because the set holds strictly earlier passes only), the root (an identifier with
# no identity), and a name with no entry — and they differ only in why the lookup missed.
# Contributions that disagree are refused at MERGE time, after minting has already succeeded, exactly
# as a module system refuses two conflicting definitions of one option; that message names the
# identity, the key and both emitters' sites. Both are `throw`, so both are catchable: a refusal a
# caller cannot catch is a refusal no test can assert on.
#
# ★ THE MINT IS A CONTRIBUTION LIKE ANY OTHER, AND THAT IS WHAT MAKES THE MERGE ONE RULE. Within a
# pass there is no order (ADR-0022), so the only outcomes an unordered fold may have are agreement
# and refusal — anything else would make the result depend on the order emitters were presented in.
# Each emitter naming an identifier contributes an identity and a set of content keys, and both are
# merged by the same rule: identical collapses, conflicting refuses. Because the identity is a total
# function of the kind, the identifier and the resolved relata, agreement on the identity IS
# agreement on the kind and the relata, so no separate check for either exists to drift.
#
# ★★ THE CROSS-PASS ARM OF THAT RULE IS RULED, AND WHAT IT RULES IS THAT REPLACEMENT IS REFUSED BY
# NAME. A later pass naming an already-frozen identifier contributes content and never yields a
# second node. Where the contribution AGREES, or adds a key no earlier pass settled, it is
# revision — indistinguishable from same-pass agreement, and uncontested. Where it DISAGREES on a
# key an earlier pass already settled, the merge refuses by name, through the same message the
# disagreement branch already writes. ADR-0016's Consequences leave exactly this room and no more:
# two emitters of one identity yield "one node with contributions from both", what the passage
# forecloses is refusal at MINTING, and "it does not foreclose refusal at content merge, which
# remains available exactly as nixpkgs refuses two conflicting definitions of one option." This
# refusal is that merge-time one.
#
# ⇒ ADDING IS REVISION, REPLACING IS RETRACTION, AND RETRACTION IS THE THING STRATIFICATION EXISTS TO
# KEEP OUT OF THE FOLD. The freeze is over membership, so the map's VALUES may be revisited — but a
# stratum's output is closed when the next begins, and the staged standard model only ever GROWS.
# Apt, Blair & Walker compose the strata as M_n = T_{P_n}↑ω(M_{n-1}), each stratum starting from the
# previous one's fixed point and the model being the last of them (printed p. 108); and the iterated
# family that construction instantiates carries its growth in the same breath — "Clearly N_0 ⊆ N_1 ⊆
# ... ⊆ N_n" (printed p. 102). A pass whose contribution REPLACED a settled value would be a step
# that shrinks, and the staged construction has no room for one.
#
# ★ AND THE READING THAT SAYS LATER-WINS FAILS ON WHO WROTE THE OVERRIDE. Pass order IS an order,
# so a later contribution is an ordered one, and the module-system analogy does admit a later
# definition winning — but only under an AUTHORED override, a definition that states the intent to
# override in itself. A pass index is positional and implicit; nobody wrote it as an override.
# Later-wins would therefore perform a replacement no author asked for and drop a settled value
# silently, which is the shape this construction exists to make impossible. An EXPLICIT
# authored-override mechanism stays expressible — a different design, carrying the intent in the
# contribution rather than in its position — and nothing here forecloses it.
#
# ── WHO OWNS THE WALK AND WHO OWNS THE SET ──
# The driver walks the schedule; the frozen set is accumulated here. That split is not a preference:
# the per-stratum record the driver hands an instance is `{ stratum, items }` and gains no third
# field, because a user-visible "is X minted yet?" during a pass would make the answer depend on
# evaluation order inside the pass — the very thing the unordered within-pass merge is built to
# avoid. The driver's own text says it hands out no frozen set. So the accumulation is a fold here,
# over the same schedule, under the same per-round forcing the driver uses, and `advance` hands the
# driver the stratum it asks for.
#
# ── ITERATIVE ENCODING, AND TOTAL FORCING AT TWO DEPTHS ──
# Both loops are folds. A walk written as a self-applying lambda costs one evaluator frame per
# iteration — Nix does not reuse the frame of a call in tail position — so its descent depth is its
# iteration count and past the call-depth guard it ends the evaluation, which `tryEval` does not
# contain. The per-round forcing is `forceFields`, taken from where it is defined rather than written
# again, and it is derived from the accumulator's own fields so a field added later is forced without
# anyone re-applying the discipline.
#
# ★ THAT DISCIPLINE REACHES FIELDS AND STOPS, WHICH IS NOT DEEP ENOUGH FOR A REFUSAL. Forcing a list
# field to weak head normal form forces the spine and not the elements, so a refusal written as an
# ELEMENT of a stratum's output would survive the whole run and fire only if some consumer happened
# to force that element — which may be never. Refusals this entry owns are properties of the CALL
# and not of a consumer's reading pattern, so each stratum forces its settled records' own fields
# (`identity`, `site`, `content` WHNF) in the round that produced them, and the return forces the
# graph shell (`nodes`, `edges`, `sites`, `strata`, `unrun`, and every collapsed key's quotient)
# without deep-walking caller `content` payloads. A caller reading one field (such as `strata`)
# therefore gets every minting, merge-conflict, and context-loss refusal, while unread values inside
# an unshared `content` field stay lazy and a real derivation in `content` is never walked.
#
# ── NO BOUND ON SIZE APPEARS ANYWHERE ──
# The run walks one stratum per declared pass. The schedule is what the emitters declared, `strata`
# is reported and compared against nothing, and no number here refuses a program for being large.
# The frozen set is an attribute set rather than a list of records because resolution is a membership
# test plus a lookup once per relatum per mint, and over a list that is a scan inside the pass loop —
# which turns a per-mint constant into a cost quadratic in the node count. That is a cost argument
# and deliberately not a refusal: no size of frozen set is inadmissible.
#
# ★ AND ONE COST TERM SURVIVES THAT CHOICE RATHER THAN BEING REMOVED BY IT, SO IT IS NAMED HERE
# INSTEAD OF LEFT FOR A READER TO FIND. The accumulation extends the frozen set once per stratum, and
# an attribute-set update copies both operands, so the run carries a residual term on the order of
# the schedule length times the size of the accumulated set. The dimension that could make that
# quadratic is the SCHEDULE LENGTH, and it is bounded by the program rather than by the input: the
# schedule is the DISTINCT DECLARED PASS INDICES, an author-written set that a large emitter list
# does not enlarge so long as emitters share pass indices — which is what a pass is for, a staging
# device rather than a per-node attribute. An emitter set declaring one distinct pass per emitter
# makes the two dimensions equal (measured: 500 emitters at 500 declared passes ⇒ 500 strata), and
# nothing here refuses it. The per-emitter work is separately linear, because the placement is
# indexed once rather than re-scanned per stratum (below). No number bounds either dimension and
# nothing is refused for being large — this is the shape stated, not a threshold.
#
# ★ `graph` REACHES THIS FILE AND STOPS, AND THE ABSENCE IS THE POINT RATHER THAN AN OMISSION. No
# line below applies it. What this entry publishes is the graph's CONTENT — vertices under their own
# names and the labelled incidence between them — as plain data, and the library bound as `graph`
# answers reachability and partition questions about a graph that has already been built. Consuming
# it here would mean this entry deciding those questions during minting, which is a different phase's
# work; the formal is in the signature because the signature is the specified surface, and its
# emptiness is what says the minting run asks the graph nothing.
{
  prelude,
  graph,
  hashIdentity,
  stratify,
}:
let
  inherit (prelude)
    attrNames
    concatMap
    filter
    foldl'
    groupBy
    head
    iterateBounded
    listToAttrs
    map
    mapAttrs
    nameValuePair
    sort
    tail
    unique
    ;

  # The round-loop forcing, taken from the module that defines it rather than written a second time:
  # two copies of a discipline agree only for as long as someone keeps them in step, and the entry's
  # own formals are the specified surface — there is no parameter through which this could arrive.
  inherit (import ./least-model.nix { inherit prelude; }) forceFields;

  # An emitter's identifier and each of its relata name a node, and both are used as attribute
  # names — the identifier in the grouping, a relatum in the frozen-set lookup — so a record in
  # either place used to abort past `tryEval` there, or earlier in the schedule's ordering.
  #
  # It answers the identifier's TEXT, because an identifier may carry store-path string context
  # (`baseNameOf pkgs.hello`) and an attribute name cannot: every table below is keyed by it
  # (`toKey`), while each record and edge keeps the identifier as the emitter wrote it.
  # The refusal text is the one `string-argument.nix` words.
  identifier = (graph.key "gen-scope").attrKey;
  toKey = identifier "mintStrata";
  #
  # Each emitter is checked as a record first, by the shared checks: a missing field is refused by
  # name, and so is an unknown one. The second is a closure held on purpose beyond R5's open record:
  # a kind-option contribution smuggled onto an emitter is
  # refused rather than dropped unread. Both are catchable, where `mintOne`'s closed pattern — which
  # now only ever meets a checked record — aborted past `tryEval`.
  emitterDoor = "gen-scope.mintStrata: an emitter";
  emitterFields = [
    "pass"
    "identifier"
    "kind"
    "relata"
    "content"
    "site"
  ];
  emitter =
    e:
    prelude.checkOptions emitterDoor emitterFields (prelude.checkRequired emitterDoor emitterFields e);
  identifiersOf = builtins.all (
    e:
    builtins.seq (emitter e) (
      builtins.seq (identifier "mintStrata: an emitter's identifier" e.identifier) (
        builtins.all (
          label:
          builtins.isString (
            identifier "mintStrata: relatum '${label}' of '${e.identifier}'" e.relata.${label}
          )
        ) (attrNames (e.relata or { }))
      )
    )
  );

  ascending = a: b: a < b;

  # The reserved identity key carrying the node's own identifier, named once so the collision a
  # relatum sharing the name would produce has a single site to read.
  identifierKey = "identifier";

  # The reserved merge key naming the mint itself. It is not a content key: contents are merged in
  # their own map, so an emitter whose content carries this name is merging a content key and not
  # colliding with anything.
  mintKey = "identity";

  # ── THE TWO REFUSAL TEXTS ──
  # Each names the coordinates that let a reader find the construction rather than the symptom: the
  # first the relatum, its label, the kind being minted and the emitting pass; the second the
  # identity, the disagreeing key and both emitters' declared sites.
  unresolvedRelatum =
    identifier: label: kind: pass:
    "gen-scope.mintStrata: unresolved relatum '${identifier}' (label '${label}', minting kind '${kind}', pass ${toString pass})";

  # The two sites are ordered by their own text rather than by the order the emitters arrived in.
  # Within a pass there is no order, so a message that named them in arrival order would move under a
  # permutation of the emitter list and the refusal would stop being a property of the program.
  conflictingContribution =
    identity: key: siteA: siteB:
    let
      first = if siteA < siteB then siteA else siteB;
      second = if siteA < siteB then siteB else siteA;
    in
    "gen-scope.mintStrata: conflicting contributions to identity '${identity}' at key '${key}' (${first}, ${second})";

  # ── THE ARGUMENT-BINDING CONSTRUCTOR ──
  # `argumentBinding { scope; name; supplyRoute; definer ? null; }` mints the identity of the binding
  # that supplied an argument: an entity kind whose identity keys are the supplying scope, the
  # argument name and the supply route, plus the definer on the one route that has one. A non-entity
  # formal (`pkgs`, `lib`) has no identity of its own — ADR-0034 excludes its content — so the binding
  # that supplied it is the identity an instance's preimage carries for it.
  #
  # Scope is an identifier, never an identity, so a binding never relates a scope by identity and the
  # root, which has no identity (ADR-0016 r7), supplies arguments like any other scope. It is the scope
  # that INTRODUCED the binding, never the one reaching it (R10): an inherited binding is one id for
  # every inheriting scope and an override is a new id.
  #
  # ★ THREE OBLIGATIONS ARE THE CALLER's, NOT ENFORCED HERE. (1) R10: a constructor handed `scope`
  # cannot tell an introducing scope from a reaching one, and the cell that discriminates it walks the
  # applying party's own scopes (gen-demo). (2) `scope` is an identifier: an identity-shaped string
  # (`argument-binding:…`) is a string like any other and mints. (3) `scope`, `name` and `definer` are
  # non-empty: an empty `scope` or `name` mints. The one empty input refused is a `moduleArgs`
  # `definer`, because `""` would satisfy "requires a definer" and collapse every module so keyed into
  # one binding; ADR-0034's key rule never yields `""`, so only a caller defect reaches that refusal.
  #
  # ★ THE ROUTE SET IS CLOSED, so a misspelt route is refused by name rather than minting a distinct
  # id that matches nothing. The four are the design's (identity design §3): the applying party's
  # `context`, an evaluation's `specialArgs`, a `_module.args` definition (`moduleArgs`) and a gen-bind
  # `wrap` binding. It grows by ruling, never by accretion — ADR-0027 Ruling 2's closed-set shape.
  # `definer` is required on `moduleArgs` and refused on every other route: it is the one route on
  # which two modules can define one name, and a definer elsewhere would split one binding into many.
  #
  # Minters of DIFFERENT routes at different gen-scope pins (gen-merge for `specialArgs` and
  # `moduleArgs`, the applying party for `context`) never need to agree, because `supplyRoute` is in
  # the preimage and their ids are distinct by construction. That assumes one minting party per route;
  # `wrap`'s minter is unnamed (the identity design names none), and two parties minting one route at
  # different pins are not covered by this argument.
  #
  # The record is open (R5), as every record step here is: an unnamed field is admitted and unread.
  # A misspelt `definer` is still caught on `moduleArgs` by the definer rule, and changes no id on any
  # other route.
  argumentBindingDoor = "gen-scope.argumentBinding";
  supplyRoutes = [
    "context"
    "specialArgs"
    "moduleArgs"
    "wrap"
  ];
  argumentBinding =
    prelude.door
      {
        name = argumentBindingDoor;
        required = [
          "scope"
          "name"
          "supplyRoute"
        ];
        optional = [ "definer" ];
        open = true;
      }
      (
        b:
        let
          field = who: noun: import ./string-argument.nix "argumentBinding: ${who}" noun;
          route = field "supplyRoute" "a supply route" b.supplyRoute;
          definer = b.definer or null;
          labels = [
            "scope"
            "name"
            "supplyRoute"
          ]
          ++ (if definer == null then [ ] else [ "definer" ]);
          valueOf =
            label:
            {
              scope = field "scope" "a scope identifier" b.scope;
              name = field "name" "an argument name" b.name;
              supplyRoute = route;
              definer = field "definer" "a definer" definer;
            }
            .${label};
        in
        if !builtins.elem route supplyRoutes then
          throw "${argumentBindingDoor}: '${route}' is not a supply route; the routes are closed (accepted: ${
            builtins.concatStringsSep ", " (map (r: "'${r}'") supplyRoutes)
          })"
        else if route == "moduleArgs" && definer == null then
          throw "${argumentBindingDoor}: supplyRoute 'moduleArgs' requires a definer, the module that defines the argument"
        else if route == "moduleArgs" && field "definer" "a definer" definer == "" then
          throw "${argumentBindingDoor}: supplyRoute 'moduleArgs' requires a non-empty definer; an empty one would make every module so keyed one binding"
        else if route != "moduleArgs" && definer != null then
          throw "${argumentBindingDoor}: a definer is given on supplyRoute '${route}', and only 'moduleArgs' takes one"
        else
          hashIdentity "argument-binding" labels valueOf
      );
in
# `mintStrata kinds emitters` (R7 rule 4): the emitters are what is minted, so they
# are the subject and go last; the kind registry is the configuration they are minted under. Both
# are positional, so no field check remains on the entry — each EMITTER is still a closed record,
# checked by name below.
builtins.mapAttrs
  (
    _: impl: kinds: emitters:
    impl { inherit emitters kinds; }
  )
  {
    mintStrata =
      { emitters, kinds }:
      let
        # ── THE SCHEDULE: THE DISTINCT DECLARED PASSES, ASCENDING ──
        # Not a range over the declared maximum and not a topological sort. Ascending, because pass N's
        # predecessors are passes 0 … N-1. Deduplicated, because the driver walks each member once and
        # a member appearing twice would re-select and re-settle the same items. Derived from the
        # declaration rather than enumerated, so a program declaring passes 0 and 1000000 runs two
        # strata instead of a million empty ones — which removes the cost without introducing a number
        # anywhere.
        schedule = sort ascending (unique (map (e: e.pass) emitters));

        # An emitter declares its own pass; the placement never reads its position in the list.
        stratumOf = e: e.pass;

        # A total order inside one stratum, on the emitter's OWN declared strings. Within a pass the
        # merge is unordered by construction, so this decides nothing about meaning — it decides only
        # that the settled sequence is a function of the program rather than of the order a caller
        # happened to write it in.
        within =
          a: b: if a.identifier != b.identifier then a.identifier < b.identifier else a.site < b.site;

        # The driver requires a way to name an item and requires it to be total. The site description
        # is that name, and it is the same string a conflicting-contribution refusal reports.
        describe = e: e.site;

        # The placement is computed ONCE over the emitter list rather than re-scanning it at each
        # stratum: a scan per stratum turns a per-emitter constant into a cost that is the emitter
        # count times the schedule length, and the engine's bar is thousands of nodes. This is a cost
        # argument and not a refusal — no schedule is inadmissible for being long.
        byPass = groupBy (e: toString e.pass) emitters;
        itemsAt = stratum: sort within (byPass.${toString stratum} or [ ]);

        # ── ONE EMITTER'S MINT ──
        # `frozen` holds what strictly earlier strata settled. Every relatum is looked up in it and an
        # identifier with no entry is refused by name; a same-pass relatum misses for the same reason a
        # nonexistent one does, which is what makes a cycle unwritable rather than detected.
        #
        # ★ THE SECOND FORMAL IS A CLOSED PATTERN, NOT A BARE NAME.
        # An `e:` binding lets `inherit (e) …` pick five names out of however many the caller supplied,
        # so a sixth field — a kind-option contribution smuggled onto an emitter, say — passes through
        # unread and unremarked. The pattern names exactly the six fields an emitter carries — the five
        # read here plus `pass`, which `itemsAt` already used to place this emitter in its stratum but
        # which still rides on the record `mintOne` receives. A caller's seventh field never reaches it:
        # `identifiersOf` refuses it by name, catchably, before anything is scheduled.
        mintOne =
          frozen:
          {
            pass,
            identifier,
            kind,
            relata,
            content,
            site,
          }:
          let
            valueOf =
              label:
              if label == identifierKey then
                identifier
              else
                let
                  relatum = relata.${label};
                in
                frozen.${toKey relatum} or (throw (unresolvedRelatum relatum label kind pass));
          in
          {
            inherit
              identifier
              kind
              relata
              content
              site
              ;
            identity = hashIdentity kind ([ identifierKey ] ++ attrNames relata) valueOf;
          };

        # ── THE ACCUMULATION ──
        # One round per scheduled stratum. Each round mints its stratum against everything strictly
        # earlier has settled and adds what it settled to the set the next round will see, which is
        # the stratum-by-stratum construction the theory names.
        accumulate =
          acc:
          let
            stratum = head acc.pending;
            settled = map (mintOne acc.frozen) (itemsAt stratum);
          in
          {
            pending = tail acc.pending;
            frozen = acc.frozen // listToAttrs (map (r: nameValuePair (toKey r.identifier) r.identity) settled);
            byStratum = acc.byStratum // {
              ${toString stratum} = settled;
            };
          };

        accumulated = iterateBounded forceFields accumulate {
          pending = schedule;
          frozen = { };
          byStratum = { };
        } schedule;

        # ── THE DRIVER'S PER-STRATUM STEP ──
        # `emitted` is empty at every stratum and that is structural rather than incidental: a stratum
        # does not produce emitters. What varies per stratum is what each emitter mints, which is a
        # function of the frozen set; WHICH emitters exist is fixed before the first stratum runs. If a
        # stratum could emit an emitter carrying a fresh declared pass, the schedule computed at the
        # start would be incomplete and the run's boundedness would be delivering silence.
        #
        # ★ `items` IS DECLARED AND NOT READ, AND THE REASON IS SHARING RATHER THAN OVERSIGHT. Nothing
        # is emitted, so the pool the driver selects from is the seed at every round and its selection
        # is this instance's own `itemsAt` applied to the same fixed list — the two agree by
        # construction. The mint for a stratum has to exist BEFORE the driver asks for it, because the
        # next stratum's frozen set is built from it; re-deriving it from `items` here would compute
        # every mint a second time. The formal stays because the record's shape is the driver's.
        #
        # ★ AND THE STRATUM'S OUTPUT IS FORCED THROUGH HERE. The driver's per-round discipline reaches
        # the accumulator's fields, which for a list is the spine, so a refusal living inside an
        # element would survive the run. Forcing it in the round that produced it is what puts the
        # refusal at the pass that caused it.
        # ── DERIVATION BOUNDARY AND QUOTIENT HELPERS ──
        # Bound inside `mintStrata` (nothing added at file load) and outside `mergeGroup` (zero
        # per-node closures).
        #
        # `isDerivation` matches ADR-0034 and `folds.nix`'s `comparedByPath`, checking `outPath`
        # presence before reading `type` so an unrelated attrset's `type` is never probed.
        isDerivation =
          v:
          builtins.isAttrs v
          && v ? outPath
          && (v.type or null) == "derivation"
          && builtins.isString v.outPath;
        isComposite = v: builtins.isList v || (builtins.isAttrs v && !isDerivation v);

        # Cheap first look over two equal colliding composites: walks both sides together without
        # entering any derivation body and checks each derivation pair through `carried`. Returns
        # `true` iff every branch reached a leaf or derivation; returns `false` if any composite
        # remained unseen, in which case `mergeGroup` falls back to deep-forcing both whole records
        # (unshared keys included) so nothing that whole-record forcing stops can serve unseen.
        # No depth is promised as a contract.
        checkComposite =
          depth: a: b:
          if builtins.isAttrs a then
            if isDerivation a then
              builtins.seq (carried a [ b ]) true
            else if depth == 0 then
              false
            else
              let
                next = depth - 1;
              in
              builtins.all (k: checkComposite next a.${k} b.${k}) (attrNames a)
          else if builtins.isList a then
            if depth == 0 then
              false
            else
              let
                next = depth - 1;
              in
              builtins.all (i: checkComposite next (builtins.elemAt a i) (builtins.elemAt b i)) (
                builtins.genList (i: i) (builtins.length a)
              )
          else
            true;

        # Each kept string absorbs its twins' store contexts (`prelude.absorb`). Each kept top-level
        # derivation checks `outPath` contexts directly across `kept` and `twins` first (so a
        # derivation also carrying `__toString` cannot mask a differing `outPath` context),
        # delegating any refusal to `prelude.absorb` on stripped derivation shells; when `kept` or
        # any twin carries `__toString`, `prelude.absorb` also checks `__toString` context.
        # Non-string, non-derivation values are returned unwalked.
        carried =
          kept: twins:
          if builtins.isString kept then
            prelude.absorb {
              fn = "gen-scope.mintStrata";
              subject = "a collapsed node";
              at = "";
            } kept twins
          else if isDerivation kept then
            let
              outCtx = d: builtins.substring 0 0 d.outPath;
              keptOut = outCtx kept;
              lostOut = builtins.concatStringsSep "" (map outCtx twins);
              outOk =
                !(builtins.hasContext lostOut)
                || builtins.getContext (keptOut + lostOut) == builtins.getContext keptOut;
            in
            if !outOk then
              prelude.absorb
                {
                  fn = "gen-scope.mintStrata";
                  subject = "a collapsed node";
                  at = "";
                }
                {
                  type = "derivation";
                  inherit (kept) outPath;
                }
                (
                  map (d: {
                    type = "derivation";
                    inherit (d) outPath;
                  }) twins
                )
            else if kept ? __toString || builtins.any (d: d ? __toString) twins then
              prelude.absorb {
                fn = "gen-scope.mintStrata";
                subject = "a collapsed node";
                at = "";
              } kept twins
            else
              kept
          else
            kept;

        advance =
          { stratum, items }:
          {
            emitted = [ ];
            settled =
              let
                produced = accumulated.byStratum.${toString stratum};
              in
              if
                builtins.all (
                  {
                    identity,
                    site,
                    content,
                    ...
                  }:
                  builtins.seq identity true && builtins.seq site true && builtins.seq content true
                ) produced
              then
                produced
              else
                produced;
          };

        run = stratify {
          inherit
            schedule
            stratumOf
            within
            advance
            describe
            ;
          seed = emitters;
        };

        # ── THE MERGE ──
        # Every contribution to one identifier, in schedule order with the within-stratum order inside
        # it. The identity is checked first because it is the mint: contributions that disagree about
        # WHICH node they are describing have not reached the question of what its content is.
        mergeGroup =
          records:
          let
            first = head records;
          in
          # One record has no twin, no conflict, and no quotient: force its content attrset keys
          # without walking caller values or rebuilding the attrset key by key. The test is `==`
          # and not `<`, which Nix evaluates through a call whose operand is a thunk, one per node.
          if builtins.length records == 1 then
            {
              inherit (first)
                identifier
                identity
                kind
                relata
                ;
              content = builtins.seq (attrNames first.content) first.content;
              sites = [ first.site ];
            }
          # ── A COLLAPSE IS A QUOTIENT (ADR-0034) ──
          # The merge compares agreeing contributions by `==`, which does not see string context, so
          # keeping the first record's values would drop twins' store dependencies. Each kept STRING
          # absorbs its twins' contexts through `prelude.absorb`, and each kept top-level DERIVATION
          # checks `outPath` (plus `__toString` when present) through `carried`, refusing any
          # context loss by name.
          #
          # ★ STRINGS AND TOP-LEVEL DERIVATIONS ONLY, SO NO ARBITRARY CONTENT IS WALKED. Colliding
          # composite values (lists or non-derivation attrsets) keep C++ `deepSeq` in `sameValue`
          # before `==`, so nested real derivation collisions still stop loudly rather than losing
          # context silently, while nested lists/sets of strings or bare derivations keep the first
          # emitter's contexts only (open defect, stated in the README).
          #
          # Every shared key is discovered ONCE via `byKey` (`builtins.zipAttrsWith`, O(E · K))
          # rather than accumulating a list per collision, so colliding keys stay linear in both
          # emitters and keys while `forcedContent` forces `carried` only on shared keys and never
          # forces unshared keys.
          else
            let
              rest = tail records;
              disagreeing = filter (r: r.identity != first.identity) rest;
              contributed =
                foldl'
                  (
                    acc: r:
                    foldl' (
                      a: key:
                      if a.content ? ${key} then
                        let
                          av = a.content.${key};
                          rv = r.content.${key};
                        in
                        if isComposite av && isComposite rv then
                          if builtins.deepSeq av (builtins.deepSeq rv (av == rv)) then
                            if checkComposite 3 av rv then
                              a
                            else
                              builtins.deepSeq a.content (
                                builtins.deepSeq r.content (if a.deep then a else a // { deep = true; })
                              )
                          else
                            throw (conflictingContribution first.identity key a.sites.${key} r.site)
                        else if av == rv then
                          a
                        else
                          throw (conflictingContribution first.identity key a.sites.${key} r.site)
                      else
                        let
                          next = {
                            content = a.content // {
                              ${key} = r.content.${key};
                            };
                            sites = a.sites // {
                              ${key} = r.site;
                            };
                            inherit (a) deep;
                          };
                        in
                        builtins.seq (forceFields next) next
                    ) acc (attrNames r.content)
                  )
                  {
                    inherit (first) content;
                    sites = mapAttrs (_: _: first.site) first.content;
                    deep = false;
                  }
                  rest;
              byKey = builtins.zipAttrsWith (_: vs: vs) (map (r: r.content) records);
              content = mapAttrs (
                _: vs: if builtins.length vs == 1 then head vs else carried (head vs) (tail vs)
              ) byKey;
              forcedContent =
                if
                  builtins.seq contributed (
                    (!contributed.deep || builtins.deepSeq contributed.content true)
                    && builtins.all (key: builtins.length byKey.${key} == 1 || builtins.seq content.${key} true) (
                      attrNames byKey
                    )
                  )
                then
                  content
                else
                  content;
            in
            if disagreeing != [ ] then
              throw (conflictingContribution first.identity mintKey first.site (head disagreeing).site)
            else
              {
                inherit (first) identity;
                identifier = carried first.identifier (map (r: r.identifier) rest);
                kind = carried first.kind (map (r: r.kind) rest);
                relata = mapAttrs (label: v: carried v (map (r: r.relata.${label}) rest)) first.relata;
                content = forcedContent;
                sites = map (r: r.site) records;
              };

        merged = mapAttrs (_: mergeGroup) (groupBy (r: toKey r.identifier) run.settled);

        # One node plus one edge per relatum, each edge carrying the label that keyed the identity.
        # Emitted in the node map's own key order with each node's labels in theirs, so the sequence is
        # a function of the program rather than of the order the strata happened to settle in.
        result = {
          nodes = mapAttrs (_: node: {
            inherit (node)
              identity
              kind
              content
              ;
          }) merged;

          edges = concatMap (
            identifier:
            map (label: {
              from = merged.${identifier}.identifier;
              to = merged.${identifier}.relata.${label};
              inherit label;
            }) (attrNames merged.${identifier}.relata)
          ) (attrNames merged);

          # A sibling of `nodes`, not a fourth field on it: `sites.<identifier>` is the ordered list
          # of every settled record's site that contributed to that identifier's collapse. Provenance
          # is the graph's own contribution set (ADR-0010 §2), so it is recoverable here rather than
          # folded into the closed `{ identity; kind; content; }` node record above.
          sites = mapAttrs (_: node: node.sites) merged;

          # The driver's own two, carried rather than re-derived. `unrun` is the list the driver
          # returned — not filtered, not re-typed, not replaced by a constant. On every run it is empty
          # by theorem, because the schedule is derived FROM the declared passes and no emitter's pass
          # can fall outside it; it is carried because the driver's result carries it, and it is a fact
          # a caller may read rather than a channel anything here depends on.
          inherit (run) strata unrun;
        };
        # Force the graph shell (`nodes` identities/kinds/content shells, string-only `edges` and
        # `sites` via C++ `deepSeq`, `strata`, and `unrun` spine) without deep-walking caller
        # `content` payloads. Every minting, merge-conflict, and context-loss refusal fires at call
        # time even if the caller reads only `.strata`.
        forceResult =
          if
            builtins.all (
              {
                identity,
                kind,
                content,
                ...
              }:
              builtins.seq identity true && builtins.seq kind true && builtins.seq content true
            ) (builtins.attrValues result.nodes)
            && builtins.deepSeq result.edges true
            && builtins.deepSeq result.sites true
            && builtins.seq result.strata true
            && builtins.all (item: builtins.seq item true) result.unrun
          then
            result
          else
            result;
      in
      # The schema stratum is forced and never read, and the forcing establishes LESS than a reader
      # might take from it, so its reach is stated. `seq` forces to weak head normal form, which
      # establishes that `kinds` is a VALUE this call received rather than a fixpoint it participates
      # in — the property the argument boundary exists for. It does NOT establish that every option
      # inside it evaluated: measured on this construction, a throw AS the kinds value fires while a
      # throw as one option inside it passes. That gap is not closed here, because what is owed is
      # dataflow and not a check: the entry is outside the fixpoint that produces kind options and
      # holds no handle with which to re-open one, so contributing an option after minting has begun is
      # not a refused contribution but an expression with nowhere to attach. Deepening the forcing
      # would buy a different property — that the caller's options are total — which is the caller's
      # own and is not what the argument boundary is for.
      #
      # The emitters' names are checked after `kinds` and before anything is scheduled, because the
      # schedule's own ordering compares identifiers and would abort on a record first.
      builtins.seq kinds (builtins.seq (identifiersOf emitters) forceResult);
  }
// {
  inherit argumentBinding;
}
