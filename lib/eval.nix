# HOAG evaluator: demand-driven with co-located _eval memoization.
#
# Nix's native lazy evaluation provides scheduling, memoization, and cycle
# detection (Mokhov et al., 2018). Evaluation happens exactly once per (node, attrName) —
# including on dynamically synthesized nodes (Vogt et al., 1989). Where an attribute's value is
# itself a function (a caller-written parameterized attribute, hand-rolled with no combinator of
# this library's own — `paramAttr` carried that shape and was retired, see README's "Retired:
# paramAttr"), the memo covers the CLOSURE the declaration returns, once, same as any other
# value; it does not extend to that closure's own applications, which are ordinary Nix function
# calls and recompute on every call. That is a fact about function application, not an exception
# to this claim.
#
# The key insight: Nix attrset VALUES are lazy but KEYS are eager. The only way
# to get O(1) attribute access is an attrset entry. We co-locate the memoization
# cache (_eval) ON each node when it is materialized by its parent's `children`
# or `derived-children` attribute.
{
  prelude,
  requireScope,
  requireDeclaredDependencies,
  graph,
  # The key former under this library's name; defaulted so a caller wiring the module by hand keeps
  # its four formals, and passed once by `lib/default.nix` so the library applies it once.
  key ? graph.key "gen-scope",
}:
let
  door = import ./door.nix { inherit prelude; };
  nonSetDecls = import ./non-set-decls.nix;
  structural = import ./structural.nix { inherit prelude; };
  inherit (structural) edgesField;
  interface = import ./interface.nix { inherit prelude; };

  # What Nix can apply, gen-prelude's one definition (`isApplicable`, the fuelled `__functor` walk):
  # the circular carrier decides it of a `leq` exactly as the kind registry decides it of a `resolve`.
  callable = prelude.isApplicable;

  # `eval`'s default decision, bound by name so the defaulted formal shares this value rather
  # than allocating a selection of it per evaluation.
  inherit (interface) coldDecision;

  # The round state an evaluation starts in, with no round open (the fields are read at `mkAccessor`
  # in `eval`). It reads nothing of any evaluation, so it is one constant shared by all of them.
  closedRound = {
    open = false;
    members = { };
    qsnap = { };
    level = 0;
    provisional = false;
    path = [ ];
    qcur = { };
  };

  # The accessors' identifier arguments are node identifiers; anything else is refused by the
  # accessor's name before it reaches an attribute lookup. It answers the identifier's TEXT: an id
  # may carry store-path string context (`baseNameOf pkgs.hello`) and an attribute name cannot, so
  # every table the evaluator keys by id is read through this key, while the records it answers
  # keep the id as the caller wrote it. The refusal text is the one
  # `string-argument.nix` words, since gen-graph's key former says it in the same words.
  identifier = key.attrKey;
  strip = builtins.replaceStrings [ "." ] [ "" ];

  # A read of an attribute the evaluation does not declare. Two names the calculus reads by
  # construction are refused with what the caller has to declare (`calculus.nix`): the boundary-mark
  # floor, which is never read as open when absent, and a letter's `edges-<l>`, which is never read
  # as no edges. Every other name keeps the generic text.
  unknownAttribute =
    id: attrName:
    if attrName == structural.markAttribute then
      "gen-scope: node '${id}' is read for its boundary marks, but this evaluation declares no `${attrName}` attribute — a scope that declares no boundary mark; `_: _: [ ]` states none. An absent mark is never read as an open floor (ADR-0026)."
    else if prelude.hasPrefix structural.edgePrefix attrName then
      "gen-scope: node '${id}' is read for the edges of letter '${prelude.removePrefix structural.edgePrefix attrName}', but this evaluation declares no `${attrName}` attribute; an undeclared letter is refused rather than read as no edges (declare `${attrName}`, answering `[ ]` where a node has none)."
    else
      "gen-scope: unknown attribute '${attrName}' on node '${id}'";

  # THE `nta` CHILD IDENTIFIER — an injective encoding of (host id, NTA name, group, key), and its
  # total decoder.
  #
  # The identifier is a function of the child's coordinates and never of its seed: a child's seed
  # may change while the child stays the same child, and an identifier read off content would make
  # every such change a different node. This is an IDENTIFIER in ADR-0016 ruling 5's sense (taken by
  # declaration), not an identity; nothing here reaches the minting authority.
  #
  # THE ENCODING IS LENGTH-PREFIXED, not escaped. The host coordinate of a nested child is itself an
  # `nta` identifier, so an escaping scheme would compound its escapes once per level, and a
  # separator-splitting decoder over such strings needs a regular expression whose backtracking
  # depth grows with the input. A length prefix is read with bounded string operations alone:
  #
  #   nta:<len host>:<host><len name>:<name><len group>:<group><len key>:<key>
  #
  # `decodeNta` answers the four coordinates for every string this encoder produces and `null` for
  # every other string, including a registered-shape id and a string whose length fields are
  # written with a leading zero (the encoder never writes one), so `decodeNta (mintNtaId t) == t`
  # and the decoder is a recognizer of the encoder's image. It forces no record.
  #
  # Disjointness from REGISTERED identifiers is not claimed here: a caller may register any string.
  # That collision is refused by name where an `nta` group's key set is forced (`ntaFrom` below).
  ntaIdPrefix = "nta:";

  mintNtaId =
    host: name: group: key:
    "${ntaIdPrefix}${toString (builtins.stringLength host)}:${host}${toString (builtins.stringLength name)}:${name}${toString (builtins.stringLength group)}:${group}${toString (builtins.stringLength key)}:${key}";

  # Reads one `<len>:<text>` field at offset `at` of `s`, or null. The length is at most the
  # string's own length, so its digit run is bounded by the digit count of that length.
  readNtaIdField =
    s: at:
    let
      total = builtins.stringLength s;
      maxDigits = builtins.stringLength (toString total);
      colonAt =
        i:
        if i > maxDigits || at + i >= total then
          null
        else if builtins.substring (at + i) 1 s == ":" then
          i
        else
          colonAt (i + 1);
      c = colonAt 1;
      digits = if c == null then "" else builtins.substring at c s;
      ok = c != null && builtins.match "0|[1-9][0-9]*" digits != null;
      len = if ok then builtins.fromJSON digits else 0;
      start = at + c + 1;
    in
    if !ok || start + len > total then
      null
    else
      {
        value = builtins.substring start len s;
        next = start + len;
      };

  # The prefix is tested before any field is bound, so a string outside the image allocates nothing: `node`'s
  # `nta` arm decodes every non-root identifier it is handed.
  decodeNta =
    id:
    if !builtins.isString id || builtins.substring 0 4 id != ntaIdPrefix then
      null
    else
      let
        total = builtins.stringLength id;
        plen = builtins.stringLength ntaIdPrefix;
        h = readNtaIdField id plen;
        n = if h == null then null else readNtaIdField id h.next;
        g = if n == null then null else readNtaIdField id n.next;
        k = if g == null then null else readNtaIdField id g.next;
      in
      if
        !builtins.isString id || builtins.substring 0 plen id != ntaIdPrefix || k == null || k.next != total
      then
        null
      else
        {
          host = h.value;
          name = n.value;
          group = g.value;
          key = k.value;
        };

  # The round loop's forcing discipline, taken from where it is defined rather than written a
  # seventh time (the same import `lib/mint.nix` takes): the shared round is `forceFields`'
  # sixth consumer, not the second implementation.
  inherit (import ./least-model.nix { inherit prelude; }) forceFields;

  # ── THE CIRCULAR DECLARATION, READ AT THE DEMAND PATH ──
  #
  # A circular attribute arrives as the kind-tagged record `circular` returns — { kind; carrier;
  # step } — and the classification over `attributes` values is TOTAL: a function is an ordinary
  # attribute, a record carrying kind = "circular" is a circular declaration, and anything else is
  # a malformed declaration refused by name. The evaluator therefore needs no registry of which
  # names are circular; the declaration announces its kind, and reading the attribute set answers
  # "which attributes are circular" without forcing any value.
  isCircularDecl = v: builtins.isAttrs v && (v.kind or null) == "circular";

  # THE QUOTIENT ACCESSOR OBLIGATION (ADR-0020 never-silence; ADR-0008 §3). What a quotient carrier
  # converges on is a CLASS REPRESENTATIVE under the declared order, not a fixed point of the step,
  # and the value leaves the substrate saying so. The regime is decided by the DECLARATION's
  # `quotient` term (ADR-0034: by constructor, never by inspecting a value), so a user value can
  # neither forge the tag nor escape it. A malformed carrier reads false here and falls through to
  # the demand path's `carrierDefect` refusal.
  isQuotientDecl =
    v: isCircularDecl v && builtins.isAttrs (v.carrier or null) && (v.carrier.quotient or null) == true;

  # The tag is constructed at the PRODUCER — every quotient convergence leaves through it — so every
  # channel that reaches the value without passing an accessor (`rootEval`, a child's co-located
  # `_eval`, `getTraced`, a warm prior) receives it marked, not only `getRepresentative`.
  #
  # THE `seq` IS LOAD-BEARING: it forces the ascent at the demand, so the height, antitone and
  # closure refusals fire inside the caller's `tryEval` exactly where `get` fired them, rather than
  # escaping later when `.representative` is forced.
  #
  # COST: one two-field record per quotient convergence. The `seq` adds no forcing: the ascent was
  # already forced at the WHNF of the demand. The accessors' test is an O(1) `?` plus this
  # declaration read.
  tagRepresentative =
    v:
    builtins.seq v {
      _type = "gen-scope/quotient-representative";
      representative = v;
    };

  # The two demand forms are total over declarations: `get` is the raw demand and refuses on a
  # quotient carrier, `getRepresentative` is the named demand and refuses on anything else.
  rawOnQuotient =
    id: attrName:
    "gen-scope: self.get '${attrName}' on '${id}' demands a raw value of a quotient-converged instance — its carrier declares `quotient = true`, so what converged is a class representative under the declared order and not a fixed point of the step. Read it with `getRepresentative`, which returns it tagged.";
  repOnNonQuotient =
    id: attrName:
    "gen-scope: getRepresentative '${attrName}' on '${id}' names an attribute whose declaration is not a quotient carrier — its value is not a class representative. Read it with `get`.";

  # The reason a carrier is not one, or null. Total on any value: each arm establishes what the
  # next one reads. The reason NEVER RENDERS the carrier — an order is a function, and rendering a
  # function is itself an abort no caller can catch, which would answer an uncatchable termination
  # with another one while claiming to diagnose it. The refusal fires at the declaration's FIRST
  # DEMAND, `tryEval`-catchably; at universe formation a defective declaration is simply not
  # admitted, because forcing carrier fields there would abort anonymously before this name could
  # be raised.
  #
  # The fourth term, `quotient`, is REQUIRED and TOTAL: it decides whether the instance may be a
  # simultaneous member of a shared round, and an absent declaration would decide that soundness
  # question silently. The field set is CAPPED at the four declared terms — a fifth is refused as
  # a return to the design sitting, never admitted as a refinement.
  carrierDefect =
    c:
    if c == null then
      "declares no `carrier` — a circular attribute is well defined only over one, and its three terms are a bottom, an order and a bounded height (Söderberg & Hedin 2013 §4.1)"
    else if !builtins.isAttrs c then
      "declares a `carrier` that is a ${builtins.typeOf c} rather than a { bottom, leq, height } record"
    else if !(c ? bottom) then
      "declares a `carrier` with no `bottom` (the starting point of the fixed-point iteration)"
    else if !(c ? leq) then
      "declares a `carrier` with no `leq` (the order the step is required to ascend)"
    else if !(callable c.leq) then
      "declares a `carrier` whose `leq` cannot be applied (it is ${prelude.applicableKindOf c.leq})"
    else if !(c ? height) then
      "declares a `carrier` with no `height` (the lattice's bounded height, from which the iteration bound is derived)"
    else if !builtins.isInt c.height then
      "declares a `carrier` whose `height` is a ${builtins.typeOf c.height} rather than an integer"
    else if c.height < 0 then
      "declares a `carrier` whose `height` is ${toString c.height}, and a lattice has no negative height"
    else if !(c ? quotient) then
      "declares a `carrier` with no `quotient` (whether `leq` orders a quotient of the value space rather than the raw values — required and total, because a shared round admits only antisymmetric carriers and an absent declaration would decide that soundness question silently)"
    else if !builtins.isBool c.quotient then
      "declares a `carrier` whose `quotient` is a ${builtins.typeOf c.quotient} rather than a boolean"
    else if
      builtins.attrNames c != [
        "bottom"
        "height"
        "leq"
        "quotient"
      ]
    then
      "declares a `carrier` carrying ${
        builtins.toJSON (
          builtins.filter (
            n:
            !(builtins.elem n [
              "bottom"
              "height"
              "leq"
              "quotient"
            ])
          ) (builtins.attrNames c)
        )
      } beyond its four declared terms { bottom, leq, height, quotient } — the carrier's field set is capped by ruling, and a fifth term is a return to the design sitting rather than a refinement"
    else
      null;

  # THE COVERAGE CONDITION'S REFUSAL, AS A VALUE — the reason an acquisition through `self.node`,
  # or a read through `self.get` or `self.getRepresentative`, is not permitted, or null. It RETURNS its message and the seam raises it, because `builtins.tryEval` catches a throw
  # and discards its text: a guard that only throws is a guard whose message no cell can assert,
  # and every oracle over this contract turns on the message rather than on the fact of a refusal.
  #
  # A SELF-ACQUISITION IS PERMITTED BY CONSTRUCTION, not by a declaration: `reader == target`
  # crosses no edge, so there is no edge for the contract to govern. That is the guard's clean
  # path, and it is what the inherited-attribute idiom rests on (a parent's value being a function
  # of its own record is Knuth's semantic rule, not a dependency anyone declares).
  #
  # The message names the READER, the TARGET and the DECLARED RELATION as it stands, and it names
  # the repair — declaring the edge — rather than inviting the check to be relaxed.
  seamAcquisitionDefect =
    {
      reader,
      target,
      declared,
      # The read seam's two demand forms name the attribute read and the entry it was read through;
      # the record seam (`self.node`) names neither, and passes `null` and "self.node".
      attrName,
      through,
    }:
    # `target == null` asks about a CAPABILITY, not an edge: `through` names a field, and the answer
    # is the refusal an armed body's reader raises for it, or null where the reader raises none.
    # The table of removed fields and their repairs is local to this branch, so it exists only when
    # a capability is asked about, never at library load; the armed relation's `reader` (`eval`) names
    # the same fifteen, and `codomain-closed-reader` (C1, C3) and its refusal texts pin the two in step.
    if target == null then
      let
        # Each removed field, and the supported way to do what a body used it for.
        record = {
          _childSet = "Read the attribute through `self.get <id> <attr>`, with <id> declared among the node's dependencies.";
          _childRecords = "Read the child ids through `self._childOrder <id>` and acquire each child through `self.node`, with each child declared.";
          _walkFrom = "Acquire the node through `self.node <id>`, or read its attribute through `self.get <id> <attr>`, with <id> declared among the node's dependencies; a walk declares the nodes it walks.";
          subtreeOf = "Acquire the node through `self.node <id>`, or read its attribute through `self.get <id> <attr>`, with <id> declared among the node's dependencies; a walk declares the nodes it walks.";
          allNodes = "Enumerate `self.allNodeIds` and acquire each node through `self.node <id>`, declaring the range the traversal ranges over.";
          allNodesWhere = "Enumerate `self.allNodeIds` and acquire each node through `self.node <id>`, declaring the range the traversal ranges over.";
          nodesOfKind = "Enumerate `self.allNodeIds` and acquire each node through `self.node <id>`, declaring the range the traversal ranges over.";
          facade = "The facade is the evaluation record's published surface for a caller of the evaluation; a body reads through `self.get <id> <attr>`, with <id> declared.";
          structuralAttributes = "It is a field of the evaluation record, read by the caller of the evaluation (`(eval …).<field>`), never by a body; a body reads another node only through `self.get` or `self.node`, with the edge declared.";
          structuralEdges = "It is a field of the evaluation record, read by the caller of the evaluation (`(eval …).<field>`), never by a body; a body reads another node only through `self.get` or `self.node`, with the edge declared.";
          projectionFindings = "It is a field of the evaluation record, read by the caller of the evaluation (`(eval …).<field>`), never by a body; a body reads another node only through `self.get` or `self.node`, with the edge declared.";
          decisionFindings = "It is a field of the evaluation record, read by the caller of the evaluation (`(eval …).<field>`), never by a body; a body reads another node only through `self.get` or `self.node`, with the edge declared.";
          resolutional = "It is a field of the evaluation record, read by the caller of the evaluation (`(eval …).<field>`), never by a body; a body reads another node only through `self.get` or `self.node`, with the edge declared.";
          served = "It is a field of the evaluation record, read by the caller of the evaluation (`(eval …).<field>`), never by a body; a body reads another node only through `self.get` or `self.node`, with the edge declared.";
          provenance = "It is a field of the evaluation record, read by the caller of the evaluation (`(eval …).<field>`), never by a body; a body reads another node only through `self.get` or `self.node`, with the edge declared.";
        };
      in
      if record ? ${through} then
        "gen-scope: an armed body's reader does not carry `self.${through}`. The reader a body is handed is closed to its guarded demand forms (`node`, `get`, `getRepresentative`, `getNta`, `getHostAt`, `_childOrder`), the enumeration `allNodeIds` and the armed-reader marker `reader`, so that a body cannot read across an edge its node did not declare. ${record.${through}}"
      else
        null
    else if reader == target || builtins.elem target declared then
      null
    else
      "gen-scope: node '${reader}' ${
        if attrName == null then
          "acquired the record of node '${target}'"
        else
          "read attribute '${attrName}' of node '${target}'"
      } through `${through}`, and '${target}' is not in the dependency relation '${reader}' declared: ${builtins.toJSON declared}. A body may not read across an edge its node did not declare — the relation a grammar gate runs over is contracted at every firing, so an undeclared ${
        if attrName == null then "acquisition" else "read"
      } would make the declaration false while the evaluation still answered. Declare '${target}' among '${reader}'s dependencies; a traversal that ranges over the graph declares the range it ranges over.";

  # ── THE READER BINDING: A CLOSED RECORD OF GUARDED DEMAND FORMS ──
  # The accessor a BODY is handed, as against the one the substrate walks with. Armed, it is a
  # CLOSED record: the reader carries the guarded demand forms below, one enumeration-only name
  # (`allNodeIds`), the armed-reader marker `reader` (the constant `true`: no target, no guard, so
  # `self ? reader` tells an armed reader from an unarmed one, which never carries it), and a named refusal at each field the substrate accessor carried before the
  # reader closed (the armed relation's `reader`). A field the substrate gains later is ABSENT from it until it
  # is guarded and listed here, so a new route to another node is refused by construction rather
  # than by a guard someone remembered to add. Every name takes a target and no source, so a seam
  # cannot name the node whose body is demanding unless the reader carries it; every site that
  # APPLIES a body has that identity in hand, and binding it there is a firing check at an existing
  # seam rather than a new seam.
  #
  # Each guard spells the coverage condition inline on its admitted path and calls
  # `seamAcquisitionDefect` only to raise its refusal: the guard and the validator are two
  # spellings of one condition.
  #
  # THE RECORDS A BODY RECEIVES ARE THE RECORDS AS AUTHORED. A child record's wrapper carries the
  # co-located cache (`_eval`), which answers the child's values with no edge consulted, so `node`,
  # and `get` and `getNta` on a child-bearing attribute, hand a body the record the wrapper was built
  # from (`raw`, set only in an armed evaluation), at the attribute's depth: a field a wrap
  # site adds is absent from a body's view without being named here.
  #
  # WHAT THE CLOSURE DOES NOT REACH, stated: `allNodeIds` answers the evaluated node set's ids with
  # no edge consulted, so a body can observe a change of MEMBERSHIP undeclared; it exposes no
  # node's value. And the guard sees the acquisition, never a field read off a record a body
  # obtained legitimately, nor a node map a body closes over lexically.
  #
  # `declared == null` is the unarmed case and returns the accessor unchanged, so an evaluation
  # outside the codomain contract pays nothing and refuses nothing.
  #
  # The substrate's own acquisitions — the materialization walk, `get`'s internals, the composed
  # child-record read — stay on the raw accessor and are unguarded. That is the honest reading
  # rather than an omission: a query entry point acquires a node record with no body behind it, so
  # there is no reader whose declaration could be consulted, and a guard treating that absence as
  # the empty declaration would refuse every entry point.
  #
  # COST, by class: one record of the reader's names per root, and per body application on any
  # other node, when armed; per cross-node demand, a constant guard application and a membership
  # walk over the reader's declared list; per reader, a term linear in its out-degree d at the first
  # consultation, which forces that list; per self-read, the guard's application alone; per record
  # handed back, one select. Unarmed, nothing: every binding the closed reader adds lives on the armed
  # relation's value or the armed `rootEval`, so an unarmed evaluation binds and allocates nothing
  # for it. Always on, per the cost ruling.
  bindReader =
    declared: acc: readerId:
    if declared == null then
      acc
    else
      let
        guardedReader = declared.reader // {
          reader = true;
          ntaCursor = name: (import ./indexed.nix).byName (guardedReader.getNta name);
          node =
            targetId:
            if readerId == targetId || builtins.elem targetId (declared.dependencies readerId) then
              (
                let
                  n = acc.node targetId;
                in
                # A wrapper is the record that carries the co-located cache; it must name its
                # authored record, so a wrap site that does not aborts here rather than handing out
                # the cache.
                if n ? _eval then n.raw else n
              )
            else
              throw (seamAcquisitionDefect {
                reader = readerId;
                target = targetId;
                attrName = null;
                through = "self.node";
                declared = declared.dependencies readerId;
              });
          get =
            targetId: attrName:
            if !(readerId == targetId || builtins.elem targetId (declared.dependencies readerId)) then
              throw (seamAcquisitionDefect {
                reader = readerId;
                target = targetId;
                inherit attrName;
                through = "self.get";
                declared = declared.dependencies readerId;
              })
            else if structural.childDepth attrName == 0 then
              acc.get targetId attrName
            else
              mapAtDepth (structural.childDepth attrName) (r: r.raw) (acc.get targetId attrName);
          getRepresentative =
            targetId: attrName:
            if readerId == targetId || builtins.elem targetId (declared.dependencies readerId) then
              acc.getRepresentative targetId attrName
            else
              throw (seamAcquisitionDefect {
                reader = readerId;
                target = targetId;
                inherit attrName;
                through = "self.getRepresentative";
                declared = declared.dependencies readerId;
              });
          # The reading node's own `nta` child is another node: its id is minted from the
          # coordinates, and the edge to it is declared like any other.
          # A cursor re-enters this guard for each complete child demand.
          getNta =
            let
              guarded =
                name: group: key: attrName:
                if !builtins.elem (mintNtaId readerId name group key) (declared.dependencies readerId) then
                  throw (seamAcquisitionDefect {
                    reader = readerId;
                    target = mintNtaId readerId name group key;
                    inherit attrName;
                    through = "self.getNta";
                    declared = declared.dependencies readerId;
                  })
                else if structural.childDepth attrName == 0 then
                  acc.getNta name group key attrName
                else
                  mapAtDepth (structural.childDepth attrName) (r: r.raw) (acc.getNta name group key attrName);
            in
            guarded;
          # An `nta` child's host is another node; a reader that is no `nta` child keeps the
          # substrate's own refusal. On a child-bearing attribute the substrate's answer is reached
          # through the host's wrapped records (at `nta-children`, the reader's own wrapper), so the
          # armed answer is the same selection made through the host's AUTHORED records. The
          # substrate's answer is forced first, so every refusal it raises (unbound, round open,
          # miss) fires unchanged; a path that resolves only through a wrapper field is refused.
          getHostAt =
            attrName:
            if decodeNta readerId == null then
              acc.getHostAt attrName
            else if !builtins.elem (decodeNta readerId).host (declared.dependencies readerId) then
              throw (seamAcquisitionDefect {
                reader = readerId;
                target = (decodeNta readerId).host;
                inherit attrName;
                through = "self.getHostAt";
                declared = declared.dependencies readerId;
              })
            else if structural.childDepth attrName == 0 then
              acc.getHostAt attrName
            else if attrName == ntaChannel then
              (acc.getHostAt attrName).raw
            else
              let
                t = decodeNta readerId;
              in
              builtins.seq (acc.getHostAt attrName) (
                (import ./indexed.nix).hostSel
                  { v = mapAtDepth (structural.childDepth attrName) (r: r.raw) (acc.get t.host attrName); }
                  "v"
                  t.name
                  t.group
                  t.key
                  (
                    throw "gen-scope.nta: `getHostAt`: '${attrName}' on host '${t.host}' at NTA '${t.name}' group '${t.group}' key '${t.key}' resolves only through a record's wrapper, which an armed body's reader does not hand out; read the host's records through `self.get`, with the edge declared."
                  )
              );
          # A node's child ids: structure of the target, so the target is declared.
          _childOrder =
            targetId:
            if readerId == targetId || builtins.elem targetId (declared.dependencies readerId) then
              acc._childOrder targetId
            else
              throw (seamAcquisitionDefect {
                reader = readerId;
                target = targetId;
                attrName = "children";
                through = "self._childOrder";
                declared = declared.dependencies readerId;
              });
          # Enumeration only: the evaluated node set's ids, no node's value (stated above).
          inherit (acc) allNodeIds;
        };
      in
      guardedReader;

  # A CIRCULAR attribute's step is a body too, and it does not reach the substrate through the
  # ordinary application site: the ascent applies it against the round-indexed accessor it built for
  # the level. The reader is the instance's own node, which every one of those sites passes as the
  # step's second argument — so the binding is the same one, threaded through the declaration rather
  # than through the caller. Without this the guard would hold on one demand path and not the other,
  # and a claim about the seam would be a claim about half of it.
  bindStepReader =
    declared: step: acc: id: prev:
    step (bindReader declared acc id) id prev;

  # Universe eligibility (the membership-eligibility clause): a WELL-FORMED four-term carrier AND
  # quotient = false. Read without throwing — an instance that cannot be a member is simply not
  # admitted, and its own refusal fires at its own first demand.
  memberEligible =
    d:
    isCircularDecl d
    &&
      builtins.attrNames d == [
        "carrier"
        "kind"
        "step"
      ]
    && builtins.isAttrs (d.carrier or null)
    &&
      builtins.attrNames d.carrier == [
        "bottom"
        "height"
        "leq"
        "quotient"
      ]
    && callable d.carrier.leq
    && builtins.isInt d.carrier.height
    && d.carrier.height >= 0
    && d.carrier.quotient == false;

  # ── THE SPAWN HANDLE — a PROJECTION, never a filtered view of the evaluator ──
  #
  # A spawn builder is not handed the evaluator. It is handed this restricted accessor, through
  # which a round's in-flight value CANNOT BE NAMED by the handle's own vocabulary: the handle
  # serves ONE name, `node`, and the record it answers is RECONSTRUCTED from the node's own five
  # fields — never the evaluator's record with fields removed, which would re-acquire every field
  # a later wrapping adds (`_eval` included). A spawn declares what nodes exist; it does not
  # compute what they are worth — values are attributes, and the substrate has a place for them
  # that is not the spawn channel (ADR-0016 ruling 7's "a same-pass relatum cannot be named";
  # ADR-0033's "cycles across it are inexpressible, never detected"). What the handle does NOT
  # close is a value the consumer bound into `decls`, which it serves and delivers intact — that
  # residue is authoring law's (a computed value in a `decls` field is a modelling error), and its
  # dangerous subset re-enters the demand path and is refused there like any other read.
  spawnHandle = ev: {
    node =
      id:
      let
        n = ev.node id;
      in
      {
        id = n.id or id;
        parent = n.parent or null;
        # A served record's `decls` is the builder's to interpret, so the handle refuses one that is
        # not an attribute set by name (`non-set-decls.nix`); an absent field serves `{ }`.
        decls =
          if builtins.isAttrs (n.decls or { }) then
            n.decls or { }
          else
            throw (nonSetDecls "spawnHandle.node" id n.decls);
        kind = n.kind or null;
        # The host's edge index, the same evidence a builder read through `decls` before the index
        # left it: dropping the field would answer `{ }` for every host, without a word.
        ${edgesField} = n.${edgesField} or { };
      };
  };

  # THE ONE CHILD-RESOLUTION BINDING. Every site that asks a node for its child records — the
  # DEMAND sites that resolve a single id, and the ENUMERATION walks that descend into all of
  # them — composes `children` with `derived-children` HERE and nowhere else. It was five inline
  # copies of the same three lines across the two evaluators, and two copies of a discipline
  # agree only for as long as someone keeps them in step. A soundness obligation over spawned
  # children is then a property of THIS binding rather than a rule five call sites must each
  # remember, which is what makes such an obligation unmissable by construction.
  #
  # `ev` is the accessor the caller resolves through — the production evaluator's `self`, or the
  # debug evaluator's fresh per-`get` self, whose trace recording is exactly why it cannot be
  # the same value.
  #
  # `requireChildrenAttribute` IS THE ONE AXIS THE FIVE COPIES DISAGREED ON, and it survives as a
  # formal rather than being normalized away because the disagreement is OBSERVABLE. Against an
  # attribute set carrying no `children` at all, a demanding site read `get`'s unknown-attribute
  # refusal while a walking site read `{ }` and completed over the roots. Collapsing to either arm
  # would move live behaviour under cover of a consolidation, so the divergence was carried as an
  # argument — visible at one site and decidable in one place — rather than settled at the
  # consolidation that surfaced it.
  #
  # ★ IT IS NOW SETTLED, AND BOTH ARMS REFUSE — the formal chooses the DIAGNOSTIC, not whether
  # there is one. A DEMAND is a question about ONE id and its answer is either the record or a
  # refusal: reading `{ }` there turns "this attribute set declares no `children`" into "that node
  # has none", which is a wrong answer wearing a right shape. ★ AND THE ENUMERATION ARM READ `{ }`
  # FOR EXACTLY THE SAME REASON, which is the defect this test cannot see its way out of: the
  # condition is on the ATTRIBUTE SET, one value for the whole evaluation, so it is never the
  # heterogeneous "this node has no children" it reads like — that case is the declared attribute
  # answering `{ }`, and it is untouched. Undeclared, every descent from every node answered `{ }`,
  # and a walk that descends nothing reports a plausible PARTIAL tree: measured on a `root → a → c`
  # chain, `subtreeOf "root"` ⇒ `[ "root" ]` against the declared arm's `[ "a" "c" "root" ]`, with
  # no error. So the enumeration arm refuses too, by name and at the descent, and the two answers
  # a caller must be able to tell apart — a scope with no containment relation declared, and a
  # scope whose nodes genuinely have no children — are a refusal and a walk that returns the roots.
  #
  # ★ STRICTNESS, DECIDED AND STATED, because the consolidation left it open. This binding returns
  # the whole child-record attrset with KEYS EAGER and VALUES LAZY, and the open question was
  # whether a soundness obligation homed here would have to read each child's `kind` — which would
  # force EVERY sibling's record at demand sites that today force one. It does not, and that is a
  # consequence of where the obligation ended up rather than a concession: descent is settled at
  # registration, and the produced kind is STAMPED (written) rather than read, so nothing on this
  # path inspects a child to decide whether it is admissible. The only record read is the HOST's,
  # for its own kind, and a host is already resolved by the time anything asks it for children.
  childRecordsOf =
    {
      attributes,
      requireChildrenAttribute,
      onDemand,
    }:
    ev: id:
    let
      children =
        if requireChildrenAttribute || attributes ? ${selectionChannel} then
          ev._childSet id selectionChannel
        else
          throw "gen-scope: cannot descend from '${id}': this evaluation declares no `${selectionChannel}` attribute, so there is no containment relation to walk and a materialization would answer the entry points alone — a partial tree with nothing marking it partial. A node that genuinely has no children is a declared `${selectionChannel}` answering `{ }`, which is a different answer and stays available. Declare `${selectionChannel}`, or read the node set through `scope.nodeOrder`, which needs no descent.";
      derived = if attributes ? ${spawnChannel} then ev._childSet id spawnChannel else noChildren;
      # The `nta` half, flattened from its three-level carriage to the one-level map this binding
      # returns (`structural.flattenChildren`). The records are the carriage's own, so enumeration
      # and resolution hand out ONE record per child, carrying ONE memo.
      nta =
        if attributes ? ${ntaChannel} then
          structural.flattenChildren ntaChannel (ntaEnumerated onDemand ev id)
        else
          { };
      base = children.nodes // derived.nodes;
      crossing = builtins.filter (k: children.nodes ? ${k} || (derived.raw or derived).nodes ? ${k}) (
        builtins.attrNames nta
      );
    in
    # A half with no children answers the other half's record, so a leaf builds no merged record
    # (`tests-process`, `walk-cost-400`). `children` is tested first, as `base` reads it first.
    if nta == { } then
      if children.nodeOrder == [ ] then
        derived
      else if (derived.raw or derived).nodeOrder == [ ] then
        children
      else
        {
          nodes = base;
          nodeOrder = children.nodeOrder ++ derived.nodeOrder;
        }
        // (
          if derived ? raw then
            {
              raw = {
                nodes = children.nodes // derived.raw.nodes;
                nodeOrder = children.nodeOrder ++ derived.raw.nodeOrder;
              };
            }
          else
            { }
        )
    else if crossing != [ ] then
      throw "gen-scope.nta: node '${id}' carries an `nta` child '${builtins.head crossing}' under a key its `children` or `derived-children` also carries. The three halves compose into one child map, and a shared key would discard one record silently. An `nta` identifier is minted by the substrate, so the other half chose it: choose a key that is not an `nta` identifier."
    else
      {
        nodes = base // nta;
        nodeOrder = children.nodeOrder ++ derived.nodeOrder ++ builtins.attrNames nta;
      }
      // (
        if derived ? raw then
          {
            raw = {
              nodes = children.nodes // derived.raw.nodes // nta;
              nodeOrder = children.nodeOrder ++ derived.raw.nodeOrder ++ builtins.attrNames nta;
            };
          }
        else
          { }
      );

  # ── A ONE-LEVEL CHILD CHANNEL'S VALUE: ONE PRODUCER VALUE, TWO PROJECTIONS ──
  # A spawn builder or a `children` body returns a list of `{ name; value; }` (`listToAttrs`' own
  # input shape), whose production order is the list's, or an attribute set keyed by child id,
  # whose order is its names'. The channel normalizes it once into the record `mkRoots` returns
  # for roots, `{ nodes; nodeOrder; }`: both fields derive from the one value, so they cannot
  # disagree. Normalizing reads names, never values, so the keys-eager, values-lazy strictness
  # `childRecordsOf` states is untouched. A name written twice is two records for one identity and
  # is refused by name; so is a list entry that is not a pair, and a value that is neither shape,
  # which Nix would otherwise abort on anonymously and uncatchably.
  #
  # ★ THE RECORD IS THE MEMO CELL'S, AND `published` IS ITS ONE PROJECTION. The record is what an
  # attribute's memo holds, so the builder runs once whichever projection is read. Every route that
  # hands a child channel's value out of a memo cell (`get` on each reader, `getNta`, `evalDebug`'s
  # `get`, `getTraced` and `getNta`) answers `published`, the identity-keyed map, exactly today's
  # value for an attribute-set producer. Only `_childSet`, which `childRecordsOf` reads, receives
  # the record, and the order leaves through the query surface (`_childOrder`, `allNodeIds`), as
  # `allNodes` (a set) sits beside `allNodeIds` (ordered). On the production accessor's routes the
  # projection is written in place on `attrClass` (class 2 is exactly a depth-1 channel): applying
  # `published` there allocates a thunk for its argument on every read, which the `nta` channel's
  # per-child budget (`tests-process`, `child-cost-400`) measured.
  published = a: v: if structural.childDepth a == 1 then v.nodes else v;
  noChildren = {
    nodes = { };
    nodeOrder = [ ];
  };
  # Key-only emptiness test: `v == { }` probes `v.type` for Nix's derivation check and forces a child named `type`.
  childSetOf =
    who: v:
    if builtins.isAttrs v then
      if builtins.attrNames v == [ ] then
        noChildren
      else
        {
          nodes = v;
          nodeOrder = builtins.attrNames v;
        }
    else if builtins.isList v then
      let
        n = builtins.length v;
        positions = builtins.genList (i: i) n;
        isPair =
          e:
          builtins.isAttrs e
          &&
            builtins.attrNames e == [
              "name"
              "value"
            ]
          && builtins.isString e.name;
        malformed = builtins.filter (i: !(isPair (builtins.elemAt v i))) positions;
        names = map (e: e.name) v;
        nodes = builtins.listToAttrs v;
        # `listToAttrs` keeps a name's first entry, so this maps each name to its first position.
        firstAt = builtins.listToAttrs (
          map (i: {
            name = builtins.elemAt names i;
            value = i;
          }) positions
        );
        repeated = builtins.filter (i: firstAt.${builtins.elemAt names i} != i) positions;
      in
      if malformed != [ ] then
        throw "gen-scope: ${who} returned a list whose entry ${toString (builtins.head malformed)} is ${
          let
            e = builtins.elemAt v (builtins.head malformed);
          in
          if builtins.isAttrs e then
            "an attribute set with the fields ${builtins.toJSON (builtins.attrNames e)}"
          else
            "a ${builtins.typeOf e}"
        }. A list of children is a list of `{ name = <child id>; value = <record>; }` pairs, in production order; write each child as one."
      else if builtins.length (builtins.attrNames nodes) != n then
        throw "gen-scope: ${who} returned the child '${builtins.elemAt names (builtins.head repeated)}' twice. A child's key is its identity, so two entries under one key are two records for one node. Return each child once."
      else
        {
          inherit nodes;
          nodeOrder = names;
        }
    else
      throw "gen-scope: ${who} returned a ${builtins.typeOf v}. A child channel answers a list of `{ name = <child id>; value = <record>; }` pairs, whose order is the list's, or an attribute set keyed by child id, whose order is its names'.";

  # ── THE SPAWN CHANNEL ──
  # This attribute is the one that grows the NODE SET, and it is where the domain half of
  # well-definedness is bought or lost. It used to be a caller-written function returning whatever
  # records it liked, each carrying whatever `kind` string its author wrote — so a spawn minted a
  # fresh kind per level as freely as it minted a fresh id, and an expansion that descended nothing
  # was indistinguishable from one that did.
  #
  # THEORY. Söderberg §7 (printed 320) states the conservative termination technique as "ordering
  # the nonterminals (the node types), so that each new NTA has a lower order than its host", and in
  # Vogt's formalism an expansion produces a symbol the GRAMMAR declares: the produced symbol is
  # never a runtime choice. Both put the expansion on the node TYPE, which is why the declaration
  # lives on the kind record and not here, and why what arrives here is already known to descend —
  # `mkKind` refuses a `spawns` key outside its own `below` set, and `mkKinds` resolves each `below`
  # name to a kind minted strictly earlier, whose `depth` is strictly smaller.
  #
  # WHAT REMAINS FOR THIS BINDING is to make the produced kind the DECLARATION'S rather than the
  # body's: the builder is written under the key naming what it produces, and the kind is stamped
  # from that key. A builder that writes its own `kind` is refused by name, because that field is
  # the firing-time choice the mandate removes — the only way one could still be attempted.
  #
  # ⇒ A NON-DESCENDING OR UNDECLARED SPAWN IS INEXPRESSIBLE rather than detected. Nothing here
  # compares two ranks; the comparison happened at registration and cannot be reached from a
  # grammar. What this does is a lookup and a stamp.
  spawnChannel = "derived-children";

  # ── A NODE'S KIND, READ THROUGH ONE BINDING THAT FOLLOWS RECORDS ──
  # A REGISTERED node's kind is the registry entry its `kind` names. A SPAWNED node's kind is the
  # record its host's kind resolved in `belowKinds` under the spawn key, and an `nta` child's is its
  # host's kind; both are stamped onto the child under `kindField` by the channel that makes it, in
  # the same act that stamps `kind`, so this read is one attribute lookup for every node — O(1),
  # with no walk up the parent chain.
  #
  # ★ WHY RECORDS AND NOT NAMES. Looked up by name, a spawned node's kind is whatever the registry
  # files under its `kind`, so a registry that files a different kind there — a `//` merge of two
  # registries — re-routes the spawn chain, and a chain re-routed into a cycle diverges uncatchably.
  # Followed as records, every spawn descends a `depth` fixed when the kind was minted, whatever
  # registry value the evaluation started from: the expansion is finite by construction and does
  # not rest on the registry door.
  kindField = "_kind";

  kindOf =
    kinds: nodes: ev: id:
    kindOfNode kinds nodes id (ev.node id);

  # The same read on a record already in hand. `kind` is read in place rather than let-bound: the
  # read runs once per host, and a binding is an allocation per host.
  kindOfNode =
    kinds: nodes: id: n:
    if (n.kind or null) == null then
      null
    else if !(nodes ? ${id}) then
      n.${kindField}
    else if kinds.kinds ? ${n.kind} then
      kinds.kinds.${n.kind}
    else
      throw "gen-scope: node '${id}' carries kind '${toString n.kind}', which the supplied registry does not carry. A node's kind is a name in a registered vocabulary — register it with `mkKinds`, or build the scope through `mkRoots`, which refuses an unregistered kind at the door.";

  # ── THE SELECTION CHANNEL ──
  # `children` names WHICH of the scope's nodes stand below this one. It does not make them. A
  # record arriving here under a key the scope does not carry is a node minted while the attribute
  # is read, and it is refused by name.
  #
  # WHY THE OTHER HALF OF THIS ATTRIBUTE CLOSED. The channel used to do two things under one name:
  # select among nodes already registered, and synthesize fresh ones. The second is GROWTH, and
  # growth is what the kind order governs — a minted child's kind was whatever its body wrote, so
  # nothing could say it descended its host's. Requiring descent HERE was the arm that could not be
  # taken: this binding receives records, not provenance, so a check placed on it would bind static
  # containment too, and a directory containing a directory is same-kind by nature and would become
  # inexpressible. So the two things are separated instead of ordered. Growth leaves through the
  # spawn channel, where the produced kind is the DECLARATION's and descent is settled at
  # registration; what stays here selects, and selection moves nothing through the kind order
  # because it introduces no node to rank. ⇒ The descent guarantee covers ALL growth by
  # construction, with no second check and no cost to same-kind containment.
  #
  # THE MEMBERSHIP AUTHORITY IS THE SCOPE'S OWN NODE SET, and it is the only one that is
  # well-founded. `mkRoots` closes that set before evaluation begins — every vertex of every
  # contribution becomes a node — so the selection shape `filterAttrs (_: n: n.parent == id) roots`
  # yields a SUBSET of it by construction and passes without an author doing anything. The spawned
  # set is deliberately NOT an authority: it is what the walk through this binding produces, so
  # asking whether an id is in it is asking the question that is being answered, and a spawned node
  # is reachable through the spawn that produces it, which is what keeps growth single-pathed.
  #
  # ⇒ IT IS A KEY TEST, AND THAT IS SUFFICIENT RATHER THAN CHEAP. Keys are eager and values lazy, so
  # this forces no child record and the strictness decided at `childRecordsOf` is untouched. What
  # makes it sufficient is that for a REGISTERED id the child record is already inert: `resolveNode`
  # and `get` both answer from `roots` before this value is consulted, so a body returning a
  # different record under a registered key changes no read. The only thing a body can contribute
  # that the scope does not already hold is a new KEY — which is exactly growth, and exactly what
  # this refuses.
  selectionChannel = "children";

  selectAmong =
    nodes: declared: ev: id:
    let
      records = childSetOf "the `${selectionChannel}` body of node '${id}'" (declared ev id);
      unregistered = builtins.filter (childId: !(nodes ? ${childId})) records.nodeOrder;
    in
    if unregistered == [ ] then
      records
    else
      throw "gen-scope: node '${id}' declares child(ren) ${builtins.toJSON unregistered} that the scope does not carry. `children` SELECTS among the nodes the scope already registered — it is not a growth channel, and a record under an unregistered key is a node minted while the attribute is read, whose kind nothing can have checked descends its host's. Growth is the spawn channel's: declare it on the host's kind as `mkKind { spawns.<label> = { produced = \"<kind>\"; builder = self: id: …; }; }` with the produced kind named in that kind's `below`. To keep a node here, register it in the scope and select it.";

  spawnFrom =
    kinds: nodes: ev: id:
    let
      # A node of NO kind spawns nothing, and that is the honest reading rather than a hole: an
      # expansion descends a rank, and a node outside the kind vocabulary has no rank to descend
      # from. A registered node carrying a kind the registry does not know is refused by name in
      # `kindOf`, for a hand-built scope record and a `mkRoots` one alike.
      # A grown host reads its own record unchecked (`record`): a sibling host's builder has no part in it.
      host = kindOfNode kinds nodes id ((ev.record or ev.node) id);
      hostKind = ((ev.record or ev.node) id).kind or null;
      spawns = if host == null then { } else host.spawns;
      stamped =
        label:
        let
          inherit (spawns.${label}) produced builder;
          # The produced kind is the record the host's kind resolved under the key. A key with no
          # resolved record is a kind record updated with `//` after `mkKinds` minted it, and it is
          # refused here, where the host and the key can both be named, before anything is stamped.
          producedKind =
            host.belowKinds.${produced}
              or (throw "gen-scope: node '${id}' of kind '${hostKind}' spawns '${label}', and its kind resolves no kind '${produced}' in its `below`: the kind record was updated after `mkKinds` minted it. A spawned node's kind is the minted record its host's kind resolved, so a spawn with none has no kind to stamp. Declare the kinds through `mkKinds` rather than editing a minted kind.");
          raw =
            if isCircularDecl builder then
              throw "gen-scope: kind '${hostKind}' declares spawn '${label}' whose builder is a circular declaration. A spawn builder computes the NODE SET, and wrapping it in `circular` makes that set a fixed point of its own iterate — the per-step growth the spawn-read restriction refuses. A spawned node's ATTRIBUTES may be circular; its EXISTENCE may not. Declare the builder as a plain function."
            else
              childSetOf "kind '${hostKind}' spawn '${label}'" (
                if ev ? _spawnRaw then ev._spawnRaw label else builder (spawnHandle ev) id
              );
          # Checked against `raw`'s own KEYS — eager, and forced as WHNF the moment `stamped` is —
          # rather than inside the `mapAttrs` value below: a key colliding with an ALREADY-REGISTERED
          # node is a key `resolveNode` never re-derives past its roots-first short-circuit, so a
          # check living in that lazy per-record thunk would never be demanded and never fire for
          # exactly the case it exists to catch.
          collidingWithRegistered = builtins.filter (childId: nodes ? ${childId}) raw.nodeOrder;
          # A spawned key in the `nta` identifier space would be read as minted by the host it decodes to.
          # The prefix test first: it allocates nothing, and only a key carrying the prefix is decoded.
          colliding = builtins.filter (
            childId: builtins.substring 0 4 childId == ntaIdPrefix && decodeNta childId != null
          ) raw.nodeOrder;
          # The fields the substrate stamps, built once per entry and shared by its children: the
          # entry's label rides them under the internal field `_containedAs`, beside `parent` and the
          # kind record, and the query `containedAs` is its one reader. The kind's value (`kindValue`)
          # is stamped only when the kind declares one, decided here and never per child.
          stamp = {
            kind = produced;
            parent = id;
            _containedAs = label;
            ${kindField} = producedKind;
          }
          // (if producedKind.kindValue == null then { } else { inherit (producedKind) kindValue; });
        in
        builtins.seq producedKind (
          if colliding != [ ] then
            let
              k = builtins.head colliding;
              h = (decodeNta k).host;
            in
            throw "gen-scope: kind '${hostKind}' spawns '${label}' and its builder returned a child '${k}', a key in the `nta` identifier space: ${
              if h == id then
                "it spells an identifier the `nta` channel of '${id}' itself mints"
              else
                "it decodes to host '${h}', not '${id}'"
            }. An `nta` identifier is minted by the substrate from its host's coordinates, so a spawned key may not spell one, whichever host it names. Choose a key that is not an `nta` identifier."
          else if collidingWithRegistered != [ ] then
            throw "gen-scope: kind '${hostKind}' spawns '${label}' and its builder returned a child '${builtins.head collidingWithRegistered}', which is already a registered node's id. A spawned key mints an identity nothing declared; colliding with a key the scope already carries discards whichever record materializes second, silently. Choose a key no registered node already carries."
          else
            raw
            // {
              nodes = builtins.mapAttrs (
                childId: record:
                if record ? kind then
                  throw "gen-scope: kind '${hostKind}' spawns '${label}' and its builder returned a child '${childId}' carrying its own `kind`. A spawn does not choose its child's kind: the kind is the one its entry declares as `produced`, and the substrate stamps it from there — a kind chosen while the spawn fires is one nothing can have checked descends. Drop the field."
                else if record ? kindValue then
                  throw "gen-scope: kind '${hostKind}' spawns '${label}' and its builder returned a child '${childId}' carrying its own `kindValue`. A spawn does not choose its child's kind value any more than its kind: the value is the one the produced kind declares (`mkKind { kindValue = …; }`), stamped by the substrate with its `kind` — a value chosen while the spawn fires is one no kind declared. Drop the field."
                else if record ? ${edgesField} then
                  throw "gen-scope: kind '${hostKind}' spawns '${label}' and its builder returned a child '${childId}' carrying its own `${edgesField}`. A node's edge index is the one `mkRoots` builds from the declared edge graphs, and a spawned child declares none: an index chosen while the spawn fires is an edge graph nothing declared. Drop the field."
                else if record ? containedAs || record ? _containedAs then
                  throw "gen-scope: kind '${hostKind}' spawns '${label}' and its builder returned a child '${childId}' carrying its own `containedAs`. A spawn does not choose the label of its child's containment edge any more than its kind: the label is the key its entry is declared under, answered by the substrate's `containedAs` query from that entry — a label chosen while the spawn fires is one no declaration states. Drop the field."
                else if (record.parent or id) != id then
                  throw "gen-scope: kind '${hostKind}' spawns '${label}' and its builder returned a child '${childId}' whose `parent` is '${toString record.parent}' rather than its host '${id}'. A spawn descends one level of the registered kind order, so the host IS the parent: the substrate stamps the edge from the host id in the same act that stamps `kind` from the declaration key, and a builder asserting a different containment is asserting an edge the registry never checked. Drop the field."
                # The key IS the identity: collisions are settled on `raw`'s keys, and the evaluator
                # reads `id` off the record, so a second copy that disagrees is an identity nothing
                # checked. Stamped from the key like `parent` from the host.
                else if (record.id or childId) != childId then
                  throw "gen-scope: kind '${hostKind}' spawns '${label}' and its builder returned a child '${childId}' whose `id` is ${
                    if builtins.isString record.id then "'${record.id}'" else "a ${builtins.typeOf record.id}"
                  } rather than its key '${childId}'. A spawned child's identity is the key its builder returned it under: the substrate settles collisions on that key and stamps `id` from it, so a builder asserting a different id is naming a node the key set never registered. Drop the field."
                else
                  record // stamp // { id = childId; }
              ) raw.nodes;
            }
        );
    in
    # A host declaring no spawn answers the empty channel and binds nothing more. Otherwise the
    # entries compose in `below` position of their produced kind, then by label within one kind:
    # `attrNames` is bytewise and `groupBy` keeps its input's order, so within a kind the labels are
    # bytewise, the only order an attribute set carries. Each child carries its entry's label in the stamp
    # (`_containedAs`), so the channel's record keeps no index of its own.
    if { } == spawns then
      noChildren
    else
      let
        byKind = builtins.groupBy (l: spawns.${l}.produced) (builtins.attrNames spawns);
        order = builtins.concatMap (k: byKind.${k} or [ ]) host.below;
      in
      prelude.foldl' (
        acc: label:
        let
          next = stamped label;
          collidingWithSibling = builtins.filter (childId: acc.nodes ? ${childId}) next.nodeOrder;
        in
        if collidingWithSibling != [ ] then
          throw "gen-scope: kind '${hostKind}' spawns '${label}' and its builder returned a child '${builtins.head collidingWithSibling}', which an earlier spawn on this same host already produced. Two spawns sharing a key on one host silently overwrite one another. Choose a key none of this host's own spawns already produced."
        else
          {
            nodes = acc.nodes // next.nodes;
            nodeOrder = acc.nodeOrder ++ next.nodeOrder;
          }
      ) noChildren order;

  # ── THE `nta` CHANNEL — Vogt, Swierstra & Kuiper 1989 Def. 3.14's recursive form, beside `spawns` ──
  #
  # THEORY. An NTA is a nonterminal "as well as" an attribute "defined by a semantic function"; the
  # tree is "expanded with" the value it receives and "attribute evaluation continues" (Vogt,
  # Swierstra & Kuiper 1989 §3). The hosting node "becomes the parent of the NTA" (Söderberg & Hedin
  # 2013 §2.3), and the semantic function has "the HostType node as its implicit argument, and via
  # this node, other attributes can be accessed" (§4.1). Under Vogt, `spawns` is an NTA too: it is
  # the non-recursive fragment Lemma 3.2 / Söderberg §7 make finite by kind order. `nta` is the
  # recursive `F → F̄` form Def. 3.14 admits, whose children are of the host's OWN kind and whose
  # builder reads any evaluated attribute through the ordinary accessor. The two channels differ in
  # what they READ, what they PRODUCE and how they TERMINATE, so they are two constructs, and every
  # refusal of this one carries the `nta:` token.
  #
  # THE CONTRACT. `builder : self -> id -> { <group> = { <key> = <seed>; }; }`. Group names must not
  # read attribute values and only key sets may, so resolving one child forces its own group's key
  # set alone (a flat group/key map diverges on interleaved families). A seed is a LIST OF ADDRESSES,
  # never a value: `[ { attr; def; at; } … ]` names definition `def` of the host attribute `attr` (an
  # evaluated attribute of the host whose value is a list of definitions) and a non-empty path `at`
  # of attribute names and list indices inside it. The substrate reads the addressed sub-value; a
  # builder can only point into its host's definitions, so a constant-seed builder is inexpressible.
  # The child record is STAMPED: `{ id; parent = host; kind = <host's kind>; decls.seed = [ {
  # address; value; } … ]; }` — `decls` stays an attribute set as every node's does, and each seed
  # element keeps its address beside its value, so the definition it came from stays reachable from
  # the host. The identifier is minted from (host, NTA name, group, key), never from the seed.
  #
  # ★ THE TERMINATION CLAIM, SCOPED TO ONE STEP. What the substrate constructs: every seed element is
  # a STRICT sub-value of ONE of the host's evaluated definitions (one `def`, a non-empty `at`), taken
  # into that definition and not directly into the list that carries them. So WITHIN ONE STEP the
  # seed descends the host's definition value, and a seed of several elements descends in the
  # multiset extension of the sub-value order (Dershowitz & Manna 1979). ACROSS LEVELS NO DESCENT IS
  # CLAIMED: a child's definitions are RECOMPUTED from its seed by the kind's own attributes, not
  # inherited, so a finite, well-founded definition at every level does not bound the expansion — a
  # definitions attribute answering constant data, one wrapping its seed, or one carrying a counter
  # that never repeats each re-grows at every level. The expansion is finite when every child's
  # definition value is a sub-value of its seed and the root's definition data is well-founded: each
  # branch then descends, and König's lemma closes it. A definition that back-references the list
  # carrying it (`config.t.s = config`) reaches that list through the address anyway; that is
  # cyclic data, priced below.
  #
  # ★ THE STATED PRICE. Termination is a theorem over well-founded definition data under that
  # hypothesis. Non-well-founded lazy data (cyclic, or unboundedly generated, for example a function
  # module `m = n: { ... }: { config.s = m (n + 1); }`, whose source is finite and whose value is
  # not), and definitions recomputed without descent, diverge into Nix's uncatchable abort. That is
  # Vogt, Swierstra & Kuiper 1989 Def. 3.14's unguaranteed expansion ("finite expansion of the
  # structure tree, however, is no longer guaranteed"), a stated price (ADR-0033). Refusing by name
  # through the mint's walk bounds, the deferred guarantee (β), can reach only the CYCLIC and
  # WALK-GROWING subclasses: the recomputed-without-descent class is not refusable by name short of
  # a depth bound, which ruling Q1 excludes, so it stays a price and is no deferred refusal's.
  # A CYCLE through an attribute read with no `circular` member is not detected here either: it
  # reaches Nix's abort, uncatchable and naming nothing of gen's — the price ADR-0008 §3 records for
  # every non-`circular` attribute cycle (ADR-0033 as corrected). A named, memoization-safe `nta`
  # re-entry guard is the deferred target; the debug evaluator's shadow stack refuses the same cycle
  # by name today.
  ntaChannel = "nta-children";

  # ── THE ENUMERATED VIEW OF THE `nta` CHANNEL ──
  # A kind may declare some of its NTAs ON DEMAND (`mkKind { ntaOnDemand = [ <name> ]; }`). Their
  # children are nodes of the one graph like any other (ADR-0012): minted from the host's
  # coordinates, stamped with its kind, reached by `getNta` and by identifier through the host's
  # product (`ntaTarget`). What they are not is ENUMERATED: the node set a walk materializes, a
  # node's child records and the structural projection are this view, the product without the
  # on-demand families. It is for a family whose children are unbounded and lazy, the reference
  # fold's own regress (gen-merge's evaluation's own type): every enumeration is
  # total because it never descends one, and a demand descends exactly as far as it reads.
  # `onDemand` is `null` where no registered kind declares one, so such an evaluation pays nothing.
  ntaOnDemandOf =
    kinds: nodes:
    if
      kinds == null
      || !(builtins.any (k: (k.ntaOnDemand or [ ]) != [ ]) (builtins.attrValues kinds.kinds))
    then
      null
    else
      ev: id:
      let
        k = kindOf kinds nodes ev id;
      in
      if k == null then [ ] else k.ntaOnDemand or [ ];
  ntaEnumerated =
    onDemand: ev: id:
    if onDemand == null then
      ev.get id ntaChannel
    else
      builtins.removeAttrs (ev.get id ntaChannel) (onDemand ev id);

  # ── α PROTOTYPE: a family whose groups are resolved by path (a GROUPS-AT record) ──
  # One step of an address path: an attribute name, or a list index ≥ 0.
  isStep = k: builtins.isString k || (builtins.isInt k && k >= 0);

  # The seed element `{ address; value; }` for the sub-value of `v` along `steps`, or `null` when
  # the path is absent. PRESENCE is decided by `?` and by the list's length, never by a sentinel
  # value: the addressed value rides inside the record, so a present path whose value is `null`
  # answers a record carrying `null`.
  walkAddress =
    address: v: steps:
    builtins.foldl'
      (
        r: k:
        if r == null then
          null
        else if builtins.isString k then
          if builtins.isAttrs r.value && r.value ? ${k} then
            {
              inherit address;
              value = r.value.${k};
            }
          else
            null
        else if builtins.isList r.value && k < builtins.length r.value then
          {
            inherit address;
            value = builtins.elemAt r.value k;
          }
        else
          null
      )
      {
        inherit address;
        value = v;
      }
      steps;

  # ★ WHAT A HOST PAYS, AND WHAT IT DOES NOT. A host owes its product: its record, its kind, the
  # table its seeds read, and the two closures that build the product over its coordinates
  # (`groupOf`, `productOf`). What only a refusal or a seed read enters — the refusal texts, the
  # address reader, the seed reader — is bound once, over `ntaFrom`'s lambda, as functions of the
  # host's coordinates, and never re-closed per host: a `let`-bound closure is an allocation each
  # time its scope is entered, and a host's scope is entered once per node. The two product
  # closures stay per host because they are the healthy path: lifted, each call re-passes the
  # coordinates, an environment per argument, and that costs more than the closure. The kind
  # decisions read the record the host FOLLOWS — the one `kindOfNode` answers (`nta`, `kindValue`)
  # — and never a registry entry filed under its name (`kindOfNode`'s "WHY RECORDS AND NOT
  # NAMES"). `registered` is the evaluation's own decision: the scope's node set when some
  # registered id could be a minted one (every minted id carries the prefix), `null` when none can,
  # so no key collides and the collision check mints nothing per child.
  ntaFrom =
    let
      at =
        hostKind: id: name:
        "gen-scope.nta: kind '${hostKind}' NTA '${name}' on host '${id}'";

      # A seed element's place in a refusal, rendered only when one fires.
      here =
        hostKind: id: name: group: key: i:
        "${at hostKind id name}, child '${group}'/'${key}', seed element ${toString i}";
      notAnAddress =
        hostKind: id: name: group: key: i:
        throw "${
          here hostKind id name group key i
        }: a seed element is not an address { attr : string; def : int >= 0; at : [ name | index >= 0 ]; }";

      # The record's shape is checked before its fields are bound: the pattern then never meets a
      # record it would refuse in Nix's own words, and binds each field without a selection per read.
      # `hostAttr` carries exactly the evaluation's declared names, so membership is read off it.
      readAddress =
        hostAttr: hostKind: id: name: group: key: i: a:
        if
          builtins.isAttrs a
          &&
            builtins.attrNames a == [
              "at"
              "attr"
              "def"
            ]
        then
          (
            {
              at,
              attr,
              def,
            }:
            if
              !(
                builtins.isString attr
                && builtins.isInt def
                && def >= 0
                && builtins.isList at
                && builtins.all isStep at
              )
            then
              notAnAddress hostKind id name group key i
            else if at == [ ] then
              throw "${
                here hostKind id name group key i
              }: an address with an empty path re-addresses a whole definition, which is not a strict sub-value of it. Name at least one step inside the definition."
            else if !(hostAttr ? ${attr}) then
              throw "${
                here hostKind id name group key i
              }: address does not resolve: the evaluation declares no attribute '${attr}' to carry the host's definitions"
            else
              let
                defs = hostAttr.${attr};
                r = walkAddress a (builtins.elemAt defs def) at;
              in
              if !builtins.isList defs then
                throw "${
                  here hostKind id name group key i
                }: address does not resolve: '${attr}' on the host is a ${builtins.typeOf defs}, not a list of definitions"
              else if def >= builtins.length defs then
                throw "${
                  here hostKind id name group key i
                }: address does not resolve: '${attr}' on the host holds ${toString (builtins.length defs)} definition(s), and the address names definition ${toString def}"
              else if r == null then
                throw "${
                  here hostKind id name group key i
                }: address does not resolve: the path ${builtins.toJSON at} is absent from definition ${toString def} of '${attr}'"
              else
                r
          )
            a
        else
          notAnAddress hostKind id name group key i;

      seedOf =
        hostAttr: hostKind: id: name: group: key: seed:
        if !builtins.isList seed then
          throw "${at hostKind id name}, child '${group}'/'${key}': a seed is a list of addresses into the host's evaluated definitions, and this builder returned a ${builtins.typeOf seed}. A builder points into its host's definitions and never supplies its child's definitions as a value, which is what makes a constant seed inexpressible."
        else
          prelude.imap0 (readAddress hostAttr hostKind id name group key) seed;
    in
    kinds: nodes:
    let
      registered =
        if builtins.any (n: builtins.substring 0 4 n == ntaIdPrefix) (builtins.attrNames nodes) then
          nodes
        else
          null;
    in
    # A closed evaluation decorates each family at the same dispatch that
    # validates it. Debug and open rounds consume the original product.
    declared: ev: id: wrap:
    let
      node = ev.node id;
    in
    if !(node ? kind) then
      { }
    else
      (
        hostNode@{
          kind ? null,
          ...
        }:
        let
          # The host is resolved ONCE and its kind and `kind` field are read off that one record: a reader
          # that resolves by identifier pays a resolution per call, and two per level compound into
          # 2^depth down a nested chain.

          # With no registered id in the minted image, `nodes ? id` is false for a minted id: answer
          # kindOfNode's unregistered arm without the membership test, which interns `id` as a symbol,
          # and a nested host's id grows with its depth.
          host =
            if registered == null && builtins.substring 0 4 id == ntaIdPrefix then
              (if (hostNode.kind or null) == null then null else hostNode.${kindField})
            else
              kindOfNode kinds nodes id hostNode;

          # The host attributes a seed may address, each demanded once per host: every element of every
          # child's seed reads one, and a demand per element re-ran `get`'s checks per child.
          hostAttr = builtins.mapAttrs (a: _: ev.get id a) declared;
          productOf =
            name: builder:
            let
              raw = builder ev id;
              groupOf =
                group: members:
                # a candidate group (`mkCandidates`): its members are built as a closed group's children are
                if (members._type or null) == structural.ntaCandidatesMarker then
                  members // { members = groupOf group members.members; }
                else if !builtins.isAttrs members then
                  throw "${at kind id name}: the builder's group '${group}' is a ${builtins.typeOf members} rather than an attribute set of seeds keyed by child key"
                # Checked on the group's own KEYS, eager the moment the group is forced: a minted id that
                # is a registered node's is one `resolveNode` answers from its roots-first arm, so a check
                # inside the lazy per-record thunk would never fire for exactly the case it exists for. The
                # colliding keys are listed only once one is found, so the healthy path binds nothing.
                else if
                  registered != null
                  && builtins.any (key: registered ? ${mintNtaId id name group key}) (builtins.attrNames members)
                then
                  let
                    colliding = builtins.filter (key: registered ? ${mintNtaId id name group key}) (
                      builtins.attrNames members
                    );
                  in
                  throw "${at kind id name}: group '${group}' key '${builtins.head colliding}' mints the identifier '${
                    mintNtaId id name group (builtins.head colliding)
                  }', which is already a registered node's. A registered id is answered from the scope's roots, so this child would be discarded silently. Register the node under another id."
                # The child's containment label is its NTA name, the key it is produced under here. It is
                # not stamped: the query `containedAs` reads it from this product, where `node` finds the
                # child, so an `nta` tree pays nothing per child for it.
                # The host kind's value (`kindValue`) is stamped only when that kind declares
                # one, and the child constructor is chosen here, once per group, never tested per child: an
                # `nta` kind nests (gen-merge's module tree), so a per-child charge compounds per tree.
                # Each constructor spells `mintNtaId`'s body in place, with the host bound to `id`, rather
                # than calling it: the call is a per-child charge. The spelling is character-identical in
                # both, and a cell per constructor holds it to `mintNtaId`'s image.
                else if host.kindValue == null then
                  builtins.mapAttrs (key: seed: {
                    id = "${ntaIdPrefix}${toString (builtins.stringLength id)}:${id}${toString (builtins.stringLength name)}:${name}${toString (builtins.stringLength group)}:${group}${toString (builtins.stringLength key)}:${key}";
                    parent = id;
                    inherit kind;
                    ${kindField} = host;
                    decls.seed =
                      if
                        builtins.isList raw
                        && builtins.isString (builtins.elemAt raw 1)
                        && builtins.isFunction (builtins.elemAt raw 2)
                      then
                        seedOf hostAttr kind id name group key ((builtins.elemAt raw 2) key seed)
                      else
                        seedOf hostAttr kind id name group key seed;
                  }) members
                else
                  builtins.mapAttrs (key: seed: {
                    id = "${ntaIdPrefix}${toString (builtins.stringLength id)}:${id}${toString (builtins.stringLength name)}:${name}${toString (builtins.stringLength group)}:${group}${toString (builtins.stringLength key)}:${key}";
                    parent = id;
                    inherit kind;
                    ${kindField} = host;
                    inherit (host) kindValue;
                    decls.seed =
                      if
                        builtins.isList raw
                        && builtins.isString (builtins.elemAt raw 1)
                        && builtins.isFunction (builtins.elemAt raw 2)
                      then
                        seedOf hostAttr kind id name group key ((builtins.elemAt raw 2) key seed)
                      else
                        seedOf hostAttr kind id name group key seed;
                  }) members;

            in
            if builtins.isAttrs raw then
              if wrap == null then
                builtins.mapAttrs groupOf raw
              else
                builtins.mapAttrs (wrap name null) (builtins.mapAttrs groupOf raw)
            else if !(import ./indexed.nix).is raw then
              throw "${at kind id name}: the builder returned a ${builtins.typeOf raw} rather than an attribute set of groups { <group> = { <key> = <seed>; }; }"
            else
              let
                fam = (import ./indexed.nix).prepare hostAttr name groupOf raw;
              in
              if wrap == null then fam else wrap name fam;
        in
        if host == null then { } else builtins.mapAttrs productOf host.nta
      )
        node;

  # The `nta` arm both evaluators' `node` take BEFORE any `parseParent` arm: the decoded host's
  # memoized product, one group's key set forced and nothing else. `null` when the id is not an
  # `nta` identifier of this evaluation — no decode, no channel, or a host whose kind declares no NTA
  # of that name — so a caller-chosen id that merely decodes falls through to the other arms.
  #
  # ★ THE HOST IS RESOLVED ONCE PER LEVEL. The product's names ARE its kind's `nta` names
  # (`ntaFrom`), so the kind test reads the product, and the answer carries that product for
  # `ntaLookup`: one host resolution per level, where a kind read beside a product read resolved
  # the host twice and a depth-d chain cost 2^d resolutions.
  ntaTarget =
    kinds: nodes: declared: ev: id:
    let
      t = decodeNta id;
      # the product as built: a candidate group's members answer by key (`ntaMember`), where `get` presents it
      # as its members or a refusal
      product = ev._childSet t.host ntaChannel;
    in
    if !(declared ? ${ntaChannel}) || kinds == null || t == null then
      null
    else if product ? ${t.name} then
      t // { inherit product; }
    else
      null;

  # The same decode and test for a reader that needs only the coordinates (`evalDebug`'s
  # `getHostAt` on a by-id read): the kind is read off the host's record and its product is never
  # forced, so a coordinate read evaluates nothing of the host's `nta` channel.
  ntaCoords =
    kinds: nodes: declared: ev: id:
    let
      t = decodeNta id;
      host = kindOf kinds nodes ev t.host;
    in
    if t == null || !(declared ? ${ntaChannel}) || kinds == null then
      null
    else if host != null && host.nta ? ${t.name} then
      t
    else
      null;

  ntaLookup = id: t: ntaMember "node '${id}' not reachable" t.product t.host t.name t.group t.key;

  # One child record of a host's `nta` product, by its coordinates. The
  # product is read, never an identifier: `ntaLookup` reaches it by decoding one, a reader's
  # `getNta` from the host's own record. `what` names the read in the refusal.
  ntaMember =
    what: product: host: name: group: key:
    let
      selected = (import ./indexed.nix).at product.${name} group;
    in
    if !(product ? ${name}) then
      throw "gen-scope.nta: ${what}: host '${host}' declares no NTA '${name}'"
    else if selected == null then
      throw "gen-scope.nta: ${what}: NTA '${name}' on host '${host}' yields no group '${group}'"
    else if ((selected)._type or null) == structural.ntaCandidatesMarker then
      (
        let
          g = selected;
        in
        if g.members ? ${key} then
          g.members.${key}
        else if g.incomplete != null then
          throw "gen-scope.nta: ${what}: NTA '${name}' on host '${host}' group '${group}' key '${key}' is not representable as a node: ${g.incomplete}"
        else
          throw "gen-scope.nta: ${what}: NTA '${name}' on host '${host}' yields candidate group '${group}' with no candidate '${key}'"
      )
    else if !(selected ? ${key}) then
      throw "gen-scope.nta: ${what}: NTA '${name}' on host '${host}' yields group '${group}' with no key '${key}'"
    else
      (selected).${key};

  # `f` over the values of a child-bearing attribute at its depth. `mapAttrs` is lazy in values,
  # so an `nta` group's key set is still forced alone.
  mapAtDepth =
    d: f: v:
    if d > 1 then
      (
        if (import ./indexed.nix).is v then
          (import ./indexed.nix).map (_: mapAtDepth (d - 1) f) v
        else
          builtins.mapAttrs (_: mapAtDepth (d - 1) f) v
      )
    else if (v._type or null) == structural.ntaCandidatesMarker then
      v // { members = builtins.mapAttrs (_: f) v.members; }
    else
      builtins.mapAttrs (_: f) v;

  # The refusal a reader not bound to a node answers `getNta` with: the evaluation's own record,
  # and every reader of an evaluation that runs no `nta` channel.
  ntaUnbound =
    _: _: _: _:
    throw "gen-scope.nta: `getNta` reads the reading node's own `nta` children, so it is answered only on a body's reader in an evaluation whose kinds declare an NTA. Outside a body, read a child by its identifier with `get`.";

  cursorUnbound = name: (import ./indexed.nix).byName (ntaUnbound name);

  # `getHostAt`'s refusal on a reader that is not an `nta` child's with no round open: the
  # evaluation's own record, a root's or a `children` child's reader, a child's body applied while a
  # circular round is open (it runs on the base reader), every reader of an evaluation that runs no
  # `nta` channel, and in `evalDebug` the reader of an id that is not an `nta` child's.
  hostAtUnbound =
    _:
    throw "gen-scope.nta: `getHostAt` reads the reading node's HOST's attribute at the node's own `nta` coordinates, so it is answered only on an `nta` child's reader with no circular round open. A root's or a `children` child's reader, the evaluation's own record, a child's body applied while a round is open, and every reader of an evaluation whose kinds declare no NTA have no host to read.";

  # `getHostAt`'s diagnosis once the host's attribute holds no entry at the child's coordinates, in
  # the order 2, 3, 4: an unknown attribute has no value to look into, so it is decided first.
  hostAtMiss =
    declared: isQuotientAttr: host: name: group: key: a:
    if !(declared ? ${a}) then
      throw "gen-scope.nta: `getHostAt`: unknown attribute '${a}' on host '${host}' of NTA '${name}' group '${group}' key '${key}'"
    else if isQuotientAttr a then
      throw "gen-scope.nta: `getHostAt`: '${a}' on host '${host}' of NTA '${name}' group '${group}' key '${key}' demands a raw value of a quotient-converged instance — its carrier declares `quotient = true`, so what converged is a class representative under the declared order and not a fixed point of the step; `getHostAt` reads raw values only"
    else
      throw "gen-scope.nta: `getHostAt`: host '${host}' attribute '${a}' carries no entry at NTA '${name}' group '${group}' key '${key}'";

  # The attribute set the evaluators actually run: the caller's, with the selection channel guarded
  # and the spawn channel the registry declares added. Writing the spawn channel by hand is refused —
  # it is the one surface on which an expansion could still be declared outside the kind order, and
  # leaving it open would make the order a convention rather than a property.
  #
  # BOTH CHANNELS ARE FIXED UP HERE, at the ONE place the two evaluators build the set they run, so
  # neither guard is a rule a call site remembers. The selection guard is unconditional on the
  # registry: a scope with no kinds still may not grow through `children`, because an unregistered
  # key is a node the scope does not carry whether or not any kind was declared.
  effectiveAttributes =
    entry: checked: attributes:
    let
      kinds = checked.kinds or null;
      # The channels the evaluator adds, as ONE right operand: the caller's set is copied once,
      # whichever of the three channels are present. `a // b // c` is `a // (b // c)` over the
      # same keys, so this is the set the three chained updates built, with one copy instead of
      # three.
      selection = selectAmong checked.nodes attributes.${selectionChannel};
      spawn = spawnFrom kinds checked.nodes;
      # The `nta` channel runs only where some registered kind declares an NTA: a registry that
      # declares none has no `nta` child to carry, and its attribute set stays what it was.
      nta =
        if entry == "eval" then
          ntaFrom kinds checked.nodes run
        else
          ev: id: ntaFrom kinds checked.nodes run ev id null;
      run =
        attributes
        // (
          if builtins.any (k: (k.nta or { }) != { }) (builtins.attrValues kinds.kinds) then
            if attributes ? ${selectionChannel} then
              {
                ${selectionChannel} = selection;
                ${spawnChannel} = spawn;
                ${ntaChannel} = nta;
              }
            else
              {
                ${spawnChannel} = spawn;
                ${ntaChannel} = nta;
              }
          else if attributes ? ${selectionChannel} then
            {
              ${selectionChannel} = selection;
              ${spawnChannel} = spawn;
            }
          else
            { ${spawnChannel} = spawn; }
        );
      selected =
        if attributes ? ${selectionChannel} then
          attributes // { ${selectionChannel} = selection; }
        else
          attributes;
    in
    if attributes ? ${selectionChannel} && isCircularDecl attributes.${selectionChannel} then
      throw "gen-scope.${entry}: `${selectionChannel}` is declared circular, and a child-bearing attribute cannot be. The ground is bootstrap, not growth: where the listing of the graph can grow, a shared round's universe is derived from the materialized node set, the materialization walk reads the child-bearing attributes, and a circular one there would need a round whose bound needs the walk — measured as an uncatchable infinite recursion with this refusal removed. Every other structural attribute may be circular; this one selects the node set the universe is derived from."
    else if attributes ? ${spawnChannel} then
      throw "gen-scope.${entry}: `attributes` declares `${spawnChannel}` directly. A node expansion is declared on the KIND it expands FROM — `mkKind { spawns.<label> = { produced = \"<kind>\"; builder = self: id: …; }; }` — so that the produced kind is a registered name below its host's own and the descent is settled before anything fires. Written as a bare attribute the produced kind is whatever the body returns, which is a choice made at firing time and one nothing can check. Move the builder onto its host kind's `spawns`."
    else if attributes ? ${ntaChannel} then
      throw "gen-scope.${entry}: nta: `attributes` declares `${ntaChannel}` directly. An `nta` is declared on the KIND it grows from — `mkKind { nta = { <name> = builder; }; }` — so its children are stamped with the host's kind and minted from the host's coordinates. Move the builder onto its host kind's `nta`."
    else if kinds == null then
      selected
    else
      run;

  eval =
    {
      scope,
      attributes,
      parseParent ? null,
      prior ? null,
      decision ? coldDecision,
      provenance ? [ ],
      # THE CONTRACTED DECLARED RELATION — the value `gen-graph.mkDeclaredEdges` returns, and
      # nothing else. Its absence is a THIRD state rather than the empty relation: `null` says NO
      # DECLARATION WAS SUPPLIED — this evaluation was not constructed under the codomain contract —
      # and the seam guard below is unarmed for it. A supplied relation, INCLUDING the empty one,
      # arms the guard, and the empty one then means what it says: this node declares nothing, so
      # every cross-node acquisition it makes is refused.
      #
      # The distinction is the sequencing input's own: a guard reading absence AS the empty
      # relation refuses every query entry point, which acquires node records with no reader whose
      # declaration could be consulted. Absence is a decision (`lib/interface.nix`), and the entry
      # at which the caller makes it is `foldEquations`, whose formal of this name is REQUIRED and
      # total. This one is the delegate's, and what it carries is whether that entry was used.
      #
      # ★ WHICH IS WHY `null` IS NOT PUT TO THE GUARD. The third state is this entry's own and is a
      # sequencing fact, not a candidate relation; a guard asked to adjudicate it would have to
      # admit `null` and would then admit it at `foldEquations` too, where the formal is required
      # and absence is exactly what may not be expressed. Everything that is NOT the third state is
      # a relation this entry accepts or refuses by name.
      declaredDependencies ? null,
    }:
    let
      checked = requireScope "eval" scope;
      roots = checked.nodes;

      # The relation as a function of a node, which is what every site below reads. The projection
      # is `mkDeclaredEdges`' own accessor rather than a second read of its index: the constructor
      # publishes the relation, and a consumer re-deriving it from the index would be a second
      # definition of the same lookup, free to disagree about a missing key.
      #
      # THE GUARD IS FORCED BY THIS BINDING, because `bindReader`'s unarmed test forces it at every
      # body application — the entry a caller named is the entry the message names, and an
      # evaluator reached directly says `eval` rather than borrowing the fold's name.
      #
      # ARMED, IT IS A RECORD, and unarmed `null`: `dependencies` is the relation as a function of a
      # node, and `reader` the named refusals an armed reader carries at each removed field, built once per
      # armed evaluation and shared by every reader in it. Everything the closed reader adds lives
      # on this armed value, so an unarmed evaluation binds and allocates nothing for it.
      declaredRelation =
        if declaredDependencies == null then
          null
        else
          let
            relation = requireDeclaredDependencies "eval" declaredDependencies;
          in
          builtins.seq relation {
            dependencies = relation.dependencies;
            reader =
              builtins.mapAttrs
                (
                  n: _:
                  throw (seamAcquisitionDefect {
                    reader = null;
                    target = null;
                    declared = [ ];
                    attrName = null;
                    through = n;
                  })
                )
                {
                  _childSet = null;
                  _childRecords = null;
                  _walkFrom = null;
                  subtreeOf = null;
                  allNodes = null;
                  allNodesWhere = null;
                  nodesOfKind = null;
                  facade = null;
                  structuralAttributes = null;
                  structuralEdges = null;
                  projectionFindings = null;
                  decisionFindings = null;
                  resolutional = null;
                  served = null;
                  provenance = null;
                };
          };

      # WHAT THE CALLER DECLARED versus WHAT RUNS, and the two are different sets because the spawn
      # channel is the registry's rather than the caller's. Everything below reads `runAttributes`:
      # the partition, the per-node evaluator, the memo map and `get`'s own membership test all have
      # to agree about which names exist, and reading the declared set at any one of them would make
      # a spawned node reachable by one route and unknown by another.
      #
      # The registry travels ON the scope, so the vocabulary a node's kind was validated against and
      # the vocabulary its expansions are declared in are ONE value. Two formals would be two
      # declarations that agree only while someone keeps them in step, and a disagreement between
      # them is a node whose kind is registered here and absent there.
      runAttributes = effectiveAttributes "eval" checked attributes;
      # An attribute's class is a property of its declaration, not of the node it is read at, so
      # it is decided here, once per evaluation, and never per (node, attribute) application:
      #   0 resolutional, 1 the `nta` channel, 2 another child-bearing structural, 3 other structural.
      # The quotient test is NOT bound here: it is read in place at each site (see THE QUOTIENT TEST
      # under `walkEntries`), so an evaluation allocates no per-attribute set for it.
      attrClass = builtins.mapAttrs (
        a: _:
        if !(structural.structural a) then
          0
        else if a == ntaChannel then
          1
        else if structural.childBearing a then
          2
        else
          3
      ) runAttributes;

      # The two arms of the binding above, taken once each so the divergence the five collapsed
      # copies carried has exactly two names instead of five inline spellings.
      # The child-record readers are read only by a walk or a non-root resolution, so the three are bound
      # under one name: an evaluation that reaches neither allocates one thunk for them, not three.
      childRecords.onDemand = ntaOnDemandOf (checked.kinds or null) checked.nodes;
      childRecords.strict = childRecordsOf {
        attributes = runAttributes;
        requireChildrenAttribute = true;
        inherit (childRecords) onDemand;
      };
      childRecords.lenient = childRecordsOf {
        attributes = runAttributes;
        requireChildrenAttribute = false;
        inherit (childRecords) onDemand;
      };
    in
    let
      # ── THE ROUND-INDEXED ACCESSOR FAMILY ──
      #
      # The evaluator is a FUNCTION OF THE ROUND STATE, and `self` is one member of the family:
      # `self0` is bound once with the round closed and is what `eval` returns; one further
      # accessor exists per level of an open round (and per nested ascent), dropped when the round
      # closes. The round state is a parameter of the WHOLE evaluator rather than an argument
      # threaded at call sites — Söderberg & Hedin's IN_CIRCLE / attr_visited are a global every
      # attribute evaluation reads (Figure 5 lines 1-2), and the pure transcription of a global is
      # a parameter of the fix. Route closure is then a property of WHERE the parameter is read:
      # every value route bottoms out at one application site inside one fix, so a body handed
      # `self` cannot reach an unguarded evaluator.
      #
      # The state's fields, each with its reader:
      #   open        — the demand rule's case split, the cache lifetimes, the reuse gate
      #   members     — the shared snapshot of the previous level a member read serves (CASE 2);
      #                 at the outer seat's re-check it is the earlier level CLAMPED ENTRYWISE to
      #                 the later one
      #   qsnap       — the snapshot QUOTIENTS derive against. Normally identical to `members`;
      #                 at the outer seat's re-check it stays the later level RAW, and the two
      #                 must stay separable or the seat's neutrality argument is lost
      #   level       — which level of the open round this accessor serves
      #   provisional — the ARMING RULE: below the level the round returns, no refusal raised
      #                 inside a nested ascent fires (the ascent returns its last iterate);
      #                 refusals arm at the returning level, where the inputs are the ones the
      #                 program itself produces
      #   path        — the WALKED PATH: the circular instances whose evaluation is in progress,
      #                 outermost first, each with the declaration it was entered under. A demand
      #                 re-entering an instance on it IS the cycle, and the entries between the
      #                 two occurrences are that cycle exactly — the cycle-closure check reads the
      #                 declarations on that segment and nothing else
      #   qcur        — the in-progress iterate of each nested ascent on the path, served to a
      #                 re-entry whose segment carries no quotient declaration
      # `closedRound` is the file-level constant: it reads nothing of this evaluation.
      mkAccessor =
        round:
        prelude.fix (
          self:
          let
            # The reuse vocabulary: this attribute set minus the structural partition. A structural
            # name is absent from it, so it contributes nothing to what may be served — there is
            # nothing for it to intersect with. The attribute set is one set for every node, so the
            # names do not vary by node; membership does. The per-node signature is the interface's,
            # because a substrate whose attribute set varies by node must still answer per node.
            # HELPERS NO ROOT DEMAND REACHES (the reuse vocabulary, the warm read, the `nta` reader, the
            # circular rounds, non-root resolution, the child wrapper, the walk) are members of ONE
            # binding, `deferred`: an evaluation that reaches none of them allocates one thunk for them
            # rather than one each, and one that reaches any allocates them once, as before.
            deferred.resolutionalNamesAll = structural.resolutionalNames (builtins.attrNames runAttributes);
            # A node outside the enumerated set (an on-demand `nta` child) is in no relation this
            # evaluation publishes, so a decision has no facts about it and nothing of it is reusable.
            resolutionalAt =
              nodeId:
              if self.allNodes ? ${identifier "resolutional" nodeId} then deferred.resolutionalNamesAll else [ ];

            # served nodeId = reusable nodeId ∩ resolutional nodeId. A total function, not a check
            # that can fail.
            servedAt =
              nodeId:
              builtins.filter (a: builtins.elem a deferred.resolutionalNamesAll) (decision.reusable nodeId);

            deferred.servePrior =
              nodeId: attrName:
              if prior == null then
                throw "gen-scope: the decision reuses '${attrName}' on '${nodeId}' but no prior evaluation was supplied"
              else if isQuotientDecl runAttributes.${attrName} then
                if prior ? getRepresentative then
                  prior.getRepresentative nodeId attrName
                else
                  throw "gen-scope: the decision reuses '${attrName}' on '${nodeId}', a quotient carrier, but the prior evaluation supplied carries no `getRepresentative` (its names: ${builtins.concatStringsSep ", " (builtins.attrNames prior)}). A clean quotient attribute is served through `getRepresentative`; hand `evalWarm` the prior evaluation record, not its plane facade."
              else
                prior.get nodeId attrName;

            # One per-attribute evaluator, shared by rootEval + wrapChild._eval.
            #
            # THE STRUCTURAL BRANCH FIRES FIRST AND NEVER CONSULTS THE DECISION — by branch order,
            # not by a check. Structure is always recomputed, so dirty descendants stay reachable
            # and a labelled reachability relation is never read stale. That the branch tests the
            # PARTITION rather than two literal names is what extends the law from the child
            # attributes to the whole `edges-*` family, to the relations the resolver traverses, and
            # to `includes`.
            #
            # THE COST OF THAT, ON THE RECORD: edge sets are never reused, so a warm evaluation
            # pays edge-set recomputation. That is a cost fact, not a correctness fact, and it is
            # taken deliberately — an edge set IS the labelled reachability relation, and the
            # reason structure is always recomputed applies to it exactly. If the recomputation
            # proves dominant the answer is to make the structural recompute cheaper, never to
            # serve structure from a prior evaluation.
            #
            # The second branch consults the SERVED INTERSECTION, not the decision's raw list. The
            # structural branch has already fired, so the two agree at this call site — and that is
            # exactly why the intersection is written here rather than assumed: an agreement that
            # holds because of a neighbouring branch is a fact about today's branch order, and the
            # clause this implements is about what may be served, not about which branch ran. Both
            # halves are real; neither is decoration for the other.
            # The partition test decides what may be REUSED; the declaration kind decides HOW A VALUE
            # IS COMPUTED. They are different questions about different things, so the branch that
            # answers the second sits inside the act of computing — `applyAttr`, downstream of the
            # partition on BOTH arms — and the structural always-recompute law is untouched: a
            # circular structural attribute takes the structural arm, is always recomputed, and
            # recomputing it is running or joining the round. The reuse branch is additionally gated
            # on the round being closed: a prior's settled value served inside a round would replace
            # an in-flight approximation with a value from a different world.
            #
            # `acc` is the accessor the body's reader is built on: `null` for `self`, or an `nta`
            # child's own record reader (below).
            #
            # AN `nta` CHILD IS READ THROUGH ITS OWN RECORD. Its co-located `_eval` runs its bodies on
            # a reader whose `node` and `get` answer the child's own id from the record in hand, so a
            # child never resolves itself by decoding its identifier. The record is the one the
            # host's product carries and `ntaLookup` answers, so a read by id and a read through the
            # record reach one memo cell: one evaluation per node. While a round is open the child
            # takes `wrapChild`'s refusing cache, the lifetime rule unchanged.
            #
            # `attrName` must be a member of `runAttributes`: `attrClass.${attrName}` throws Nix's
            # anonymous missing-attribute error on an undeclared name. Every caller guards it, by
            # mapping over `runAttributes` or by testing `runAttributes ? ${attrName}` first.
            evalAttr =
              acc: nodeId: attrName: fn:
              if attrClass.${attrName} != 0 then
                if attrClass.${attrName} == 1 && !round.open then
                  let
                    # The host's attributes, each read once per host through the host's own accessor
                    # (its record's reader when the host is itself an `nta` child). One evaluation
                    # is the per-node memo `get` reaches; this table is cost only. A quotient
                    # attribute is `null` here, so it never reaches `get` and the miss names it.
                    hostVals = builtins.mapAttrs (
                      a: _:
                      if
                        (runAttributes.${a}.kind or null) == "circular"
                        && (runAttributes.${a}.carrier.quotient or null) == true
                      then
                        null
                      else if a == ntaChannel then
                        (if acc != null then acc else self)._childSet nodeId a
                      else
                        (if acc != null then acc else self).get nodeId a
                    ) runAttributes;
                    # Class 1 is the registry-owned function. Only an unarmed child
                    # already has the exact reader that applyAttr would pass.
                  in
                  (
                    if declaredRelation != null then
                      applyAttr acc nodeId attrName fn
                    else if acc != null then
                      fn acc nodeId
                    else
                      fn (
                        self
                        // {
                          getNta = deferred.getNtaAt (self._childSet nodeId ntaChannel) nodeId;
                          ntaCursor = deferred.cursorAt (self._childSet nodeId ntaChannel) nodeId;
                        }
                      ) nodeId
                  )
                    (
                      name: fam:
                      let
                        groupOf =
                          group: g:
                          (
                            if (g._type or null) == structural.ntaCandidatesMarker then
                              f: members: members // { members = builtins.mapAttrs f members.members; }
                            else
                              builtins.mapAttrs
                          )
                            (
                              key:
                              childNode@{ id, ... }:
                              let
                                own = self // {
                                  # The host's equation at this child's coordinates (Söderberg & Hedin 2013
                                  # §2.3, §4.1): one selection, diagnosed only when it misses.
                                  getHostAt =
                                    a:
                                    if group ? positions && a == (builtins.elemAt fam 2).field && group.positions ? ${key} then
                                      group.positions.${key}
                                    else
                                      hostVals.${a}.${name}.${group.name or group}.${key}
                                        or ((import ./indexed.nix).hostSel hostVals a name (group.name or group) key (
                                          hostAtMiss runAttributes (
                                            a:
                                            (runAttributes.${a}.kind or null) == "circular"
                                            && (runAttributes.${a}.carrier.quotient or null) == true
                                          ) nodeId name (group.name or group) key a
                                        ));
                                  # The `nta` channel is the library's own declaration, never circular, so it needs no
                                  # quotient test.
                                  getNta = deferred.getNtaAt (
                                    if runAttributes ? ${ntaChannel} then wrapped._eval.${ntaChannel} else self._childSet id ntaChannel
                                  ) id;
                                  ntaCursor = deferred.cursorAt (
                                    if runAttributes ? ${ntaChannel} then wrapped._eval.${ntaChannel} else self._childSet id ntaChannel
                                  ) id;
                                  node = tid: if tid == id then wrapped else self.node tid;
                                  get =
                                    tid: a:
                                    if
                                      tid == id
                                      && runAttributes ? ${a}
                                      && !(
                                        (runAttributes.${a}.kind or null) == "circular"
                                        && (runAttributes.${a}.carrier.quotient or null) == true
                                      )
                                    then
                                      if attrClass.${a} == 2 then wrapped._eval.${a}.nodes else wrapped._eval.${a}
                                    else
                                      self.get tid a;
                                };
                                wrapped =
                                  childNode
                                  // {
                                    _eval = builtins.mapAttrs (evalAttr own id) runAttributes;
                                  }
                                  // (if declaredRelation == null then { } else { raw = childNode; });
                              in
                              wrapped
                            )
                            g;
                      in
                      if fam == null then
                        groupOf
                      else if builtins.elemAt fam 2 ? base then
                        (import ./indexed.nix).zip (
                          groupName: g: key: a:
                          if
                            (attrClass.${a} or null) == 0
                            && (runAttributes.${a}.kind or null) != "circular"
                            && (g._type or null) != structural.ntaCandidatesMarker
                            && g ? ${key}
                          then
                            g.${key}._eval.${a}
                          else
                            deferred.getNtaAt hostVals.${ntaChannel} nodeId name groupName key a
                        ) groupOf fam
                      else
                        (import ./indexed.nix).map groupOf fam
                    )
                else
                  let
                    # A grown host's spawn builders run on a reader that resolves the host unchecked.
                    raw =
                      if attrName == spawnChannel && acc == null && !(roots ? ${nodeId}) then
                        fn (
                          if declaredRelation == null then
                            deferred.resolve.reader
                          else
                            {
                              inherit (bindReader declaredRelation self nodeId) node;
                              inherit (deferred.resolve) record;
                            }
                        ) nodeId
                      else
                        applyAttr acc nodeId attrName fn;
                  in
                  if attrClass.${attrName} == 1 then
                    raw null
                  else if attrClass.${attrName} != 3 then
                    (
                      if structural.childDepth attrName == 1 then
                        if raw.nodeOrder == [ ] then
                          raw
                        else if attrName == spawnChannel && parseParent != null then
                          deferred.resolve.checked nodeId {
                            nodes = builtins.mapAttrs deferred.resolve.wrapSpawned raw.nodes;
                            inherit (raw) nodeOrder;
                          }
                        else if attrName == spawnChannel then
                          raw // { nodes = builtins.mapAttrs deferred.resolve.wrapSpawned raw.nodes; }
                        else
                          raw // { nodes = builtins.mapAttrs (_: deferred.wrapChild) raw.nodes; }
                      else
                        mapAtDepth (structural.childDepth attrName) deferred.wrapChild raw
                    )
                  else
                    raw
              else if !round.open && decision.isClean nodeId && builtins.elem attrName (servedAt nodeId) then
                deferred.servePrior nodeId attrName
              else
                applyAttr acc nodeId attrName fn;

            # ── THE `self.node` SEAM GUARD, AT THE ORDINARY APPLICATION SITE ──
            # A body may not ACQUIRE a node record across an edge its node did not declare. This is
            # the record seam's half of the coverage condition. Armed, `bindReader` hands a body a
            # closed record: `node` beside the guarded demand forms `get`, `getRepresentative`,
            # `getNta`, `getHostAt` and `_childOrder`, all under the same condition, the enumeration
            # `allNodeIds`, and a named refusal at each other field the substrate carries.
            # `node` is a separate entry point from `get`, and the traversal helpers —
            # `siblings`, `ancestors`, the Neron collection walks, the reverse query — reach their
            # targets through this one, so a guard here makes their dependence DECLARED rather than
            # approximated by publishing the structural relation's inverse, which is ⊤ over a
            # connected graph.
            #
            # WHAT IT DOES NOT REACH, stated rather than implied away: the guard sees the
            # ACQUISITION, never every field read off the record it returns; and a body that closes
            # over the node map lexically crosses no seam at all, so no entry point exists at which
            # any guard could sit. ADR-0030's dynamic read recorder is the live control on that
            # residual — a disagreement between what a body read and what its node declared is a
            # finding in the recorder's own terms.
            #
            # In an evaluation that runs the `nta` channel the reader also carries `getNta name group
            # key attrName`: the reading node's own `nta` child's attribute, reached through the
            # node's own product and the child's record — never by minting, decoding or resolving an
            # identifier (ADR-0006, one evaluation per node). With no round open it answers from the
            # record's `_eval`; with one open it runs the guarded per-attribute evaluator on the
            # child, as `demand` does. The host's product resolves first: an absent NTA, group or key
            # is refused by name before anything else is checked (`ntaMember`'s text, naming the
            # host). Only once that resolves does an unknown or quotient attribute refuse — as
            # `getNta`'s own door-named text (R6), not by `get`'s reused message, since the
            # caller invoked `getNta` and never minted or saw the child's identifier.
            deferred.cursorAt =
              product: host: name:
              (import ./indexed.nix).cursor (deferred.getNtaAt product host name) (
                if round.open then null else product.${name} or null
              );
            deferred.getNtaAt =
              # The host's product, as built (`ntaTarget`), read once per reader rather than once per child read.
              product: host: name: group: key: attrName:
              if
                !round.open
                && runAttributes ? ${attrName}
                && !(
                  (runAttributes.${attrName}.kind or null) == "circular"
                  && (runAttributes.${attrName}.carrier.quotient or null) == true
                )
              then
                if attrClass.${attrName} == 2 then
                  (product.${name}.${group}.${key}._eval or (ntaMember "`getNta`" product host name group key)._eval)
                  .${attrName}.nodes
                else
                  (product.${name}.${group}.${key}._eval or (ntaMember "`getNta`" product host name group key)._eval)
                  .${attrName}
              else
                let
                  child = ntaMember "`getNta`" product host name group key;
                in
                if !(runAttributes ? ${attrName}) then
                  builtins.seq child (
                    throw "gen-scope.nta: `getNta`: unknown attribute '${attrName}' on NTA '${name}' group '${group}' key '${key}' of host '${host}' (in self.get)"
                  )
                else if
                  (runAttributes.${attrName}.kind or null) == "circular"
                  && (runAttributes.${attrName}.carrier.quotient or null) == true
                then
                  builtins.seq child (
                    throw "gen-scope.nta: `getNta`: '${attrName}' on NTA '${name}' group '${group}' key '${key}' of host '${host}' demands a raw value of a quotient-converged instance — its carrier declares `quotient = true`, so what converged is a class representative under the declared order and not a fixed point of the step; `getNta` reads raw values only (in self.get)"
                  )
                else if attrClass.${attrName} == 2 then
                  (evalAttr null child.id attrName runAttributes.${attrName}).nodes
                else
                  evalAttr null child.id attrName runAttributes.${attrName};

            # The application site for caller declarations, and the total
            # classification over declaration shapes: a function is an ordinary attribute, a
            # kind-tagged record is a circular declaration, and anything else is refused by name —
            # without the third arm a malformed declaration reaches Nix as "attempt to call something
            # which is not a function", an abort carrying no name of ours.
            applyAttr =
              acc: nodeId: attrName: fn:
              if isCircularDecl fn then
                deferred.circularDemand nodeId attrName (fn // { step = bindStepReader declaredRelation fn.step; })
              else if builtins.isAttrs fn then
                throw "gen-scope: attribute '${attrName}' on '${nodeId}' is declared as a record that is not a circular declaration — an attribute is a function `self: id: value`, or the record `circular { carrier = { bottom; leq; height; quotient; }; } step` returns; anything else is refused by name rather than reaching Nix as an anonymous call error"
              else if acc != null && declaredRelation == null then
                # An `nta` child's own record reader, with no declared relation to bind onto it.
                fn acc nodeId
              else
                fn (
                  if acc != null then
                    bindReader declaredRelation acc nodeId
                  else if declaredRelation != null && rootEval.reader ? ${nodeId} then
                    rootEval.reader.${nodeId}
                  # Unarmed, `bindReader` answers its accessor unchanged, so the reader is built in place
                  # rather than handed to it.
                  else if runAttributes ? ${ntaChannel} && declaredRelation == null then
                    self
                    // {
                      getNta = deferred.getNtaAt (self._childSet nodeId ntaChannel) nodeId;
                      ntaCursor = deferred.cursorAt (self._childSet nodeId ntaChannel) nodeId;
                    }
                  else if runAttributes ? ${ntaChannel} then
                    bindReader declaredRelation (
                      self
                      // {
                        getNta = deferred.getNtaAt (self._childSet nodeId ntaChannel) nodeId;
                        ntaCursor = deferred.cursorAt (self._childSet nodeId ntaChannel) nodeId;
                      }
                    ) nodeId
                  else
                    bindReader declaredRelation self nodeId
                ) nodeId;

            # ── THE DEMAND RULE (three cases), THE ADMISSION, AND THE SHARED ROUND ──
            #
            # A demand on a circular instance from OUTSIDE any round opens one (CASE 1) — the shared
            # round when the universe holds more than one eligible instance, the degenerate own-value
            # ascent when it holds exactly one, the per-instance nested ascent when the declaration
            # says quotient = true (a coarsened order's convergence test is an own-value comparison,
            # so a quotient cannot be a simultaneous member). A demand from INSIDE an open round on a
            # fresh member reads the shared snapshot of the previous level (CASE 2). A demand
            # re-entering an instance already on the walked path IS the cycle (CASE 3): the entries
            # between the two occurrences are that cycle exactly, and admission is asked of it —
            # a quotient declaration on the segment refuses BY NAME; otherwise the re-entry is served
            # the in-progress iterate.
            # With dots in either name the final byte count locates the separator.
            deferred.instanceKey =
              nodeId: attrName:
              "${identifier "instanceKey" nodeId}.${attrName}${
                if strip nodeId == nodeId && strip attrName == attrName then
                  ""
                else
                  ".${toString (builtins.stringLength attrName)}"
              }";

            deferred.circularDemand =
              nodeId: attrName: decl:
              let
                key = deferred.instanceKey nodeId attrName;
                declExtras = builtins.filter (
                  n:
                  !(builtins.elem n [
                    "carrier"
                    "kind"
                    "step"
                  ])
                ) (builtins.attrNames decl);
                defect = carrierDefect (decl.carrier or null);
                onPath = builtins.any (e: e.key == key) round.path;
              in
              if declExtras != [ ] then
                throw "gen-scope: circular attribute on '${nodeId}' declares ${builtins.toJSON declExtras} beyond the declaration's three fields — `circular { carrier = ...; } step` returns exactly { kind, carrier, step }, and the field set is capped: a term beyond it is a return to the design sitting rather than a refinement"
              else if defect != null then
                throw "gen-scope: circular attribute on '${nodeId}' ${defect}"
              else if onPath then
                deferred.closeCycle decl key
              else if round.open && !decl.carrier.quotient then
                # CASE 2, member: one step against the previous level, served from the round's shared
                # snapshot. A member is never pushed on the path — its reads are level-map lookups,
                # and the cycle it closes is the round itself.
                round.members.${key}
                  or (throw "gen-scope: circular instance '${key}' is demanded inside an open round whose universe does not carry it — its node is outside the evaluated node set the round was derived from")
              else if decl.carrier.quotient then
                deferred.nestedAscent nodeId decl key
              else
                deferred.openRound nodeId decl key;

            # CASE 3 — the cycle-closure check, over the walked path's segment. Complete for the
            # property despite quantifying only over the path, because of the strategy split: every
            # quotient = true instance evaluated inside an open round is PUSHED (a quotient
            # declaration selects the nested ascent), so at any closure every quotient participating
            # in the cycle is on the segment. A demand that closes no cycle is checked against
            # nothing.
            deferred.closeCycle =
              decl: key:
              let
                tailFrom =
                  entries:
                  if entries == [ ] then
                    [ ]
                  else if (builtins.head entries).key == key then
                    entries
                  else
                    tailFrom (builtins.tail entries);
                seg = tailFrom round.path;
                segKeys = map (e: e.key) seg;
                declaring = map (e: e.key) (builtins.filter (e: e.quotient) seg);
              in
              if declaring != [ ] then
                throw "gen-scope: circular demand re-entered '${key}': the walked path closes the cycle ${builtins.toJSON segKeys}, and quotient declaration(s) ${builtins.toJSON declaring} are on it. A quotient carrier cannot be driven in a shared round — its convergence is an own-value comparison over classes, which a simultaneous ascent cannot answer — so the cycle is refused rather than iterated. Declare an antisymmetric order for the instances that read each other, or keep this instance out of the other's cycle."
              else
                round.qcur.${key} or decl.carrier.bottom;

            # The per-instance ascent — the landed `circular` loop, selected by a quotient
            # declaration (from outside a round: today's semantics at every arity) and by every
            # nested derivation inside an open round, where the LIFETIME RULE re-derives it from ⊥ at
            # every level: its inputs there are the enclosing round's intermediates, and are meant to
            # be — the primary's rule for an intermediate is DO NOT CACHE, not REFUSE. Below the
            # level an open round returns the ascent is PROVISIONAL (the arming rule): a refusal
            # raised inside it does not fire, and the ascent returns its LAST iterate — the value
            # before the offending step, the only one the chain invariant still covers.
            deferred.nestedAscent =
              nodeId: decl: key:
              let
                inherit (decl.carrier) leq height;
                entry = {
                  inherit key;
                  quotient = true;
                };
                continue =
                  n: prev: next:
                  let
                    ascends = leq prev next;
                  in
                  if ascends && leq next prev then
                    next
                  else if !ascends then
                    if round.provisional then
                      prev
                    else
                      throw "gen-scope: circular attribute on '${nodeId}' took a step its declared order does not ascend, at iteration ${toString n} — the step is not monotone on the declared carrier, so the iteration is not a Kleene ascent and no least fixed point is being computed"
                  else if n >= height then
                    if round.provisional then
                      next
                    else
                      throw "gen-scope: circular attribute on '${nodeId}' is still ascending after ${toString (n + 1)} steps, so the declared height of ${toString height} is exceeded — the bound is derived from the declaration, and what this refutes is the declaration rather than an iteration budget"
                  else
                    go (n + 1) next;
                go =
                  n: prev:
                  let
                    acc = mkAccessor (
                      round
                      // {
                        members = round.qsnap;
                        path = round.path ++ [ entry ];
                        qcur = round.qcur // {
                          ${key} = prev;
                        };
                      }
                    );
                  in
                  if round.provisional then
                    let
                      attempt = builtins.tryEval (decl.step acc nodeId prev);
                    in
                    if attempt.success then continue n prev attempt.value else prev
                  else
                    continue n prev (decl.step acc nodeId prev);
              in
              tagRepresentative (go 0 decl.carrier.bottom);

            # CASE 1 — a demand from outside any round on a quotient = false instance opens one.
            # The universe is the evaluated node set × the circular attribute names that could be
            # shared-round members (well-formed four-term carrier AND quotient = false), computed
            # once per round; the budget is the sum of the declared heights over it, and the derived
            # bound is Σ hᵢ + 1 — the height of the product order, a REFUSAL THRESHOLD and never a
            # stopping rule. universe ⊇ M at every level, so the budget is sound without knowing the
            # membership: a larger budget delays a refusal and can never cause one.
            #
            # A NODE SET WHOSE LISTING CANNOT GROW IS READ, NOT LISTED. Listing it runs every
            # `children` body, so a body reading a circular attribute re-entered its own listing and
            # the round aborted `infinite recursion encountered` on a program with no cycle. Where no
            # registered kind declares `spawns` or an enumerated `nta` family, every listed node is
            # registered: each registered node is a root of the walk, and `children` selects among
            # them (`selectAmong`). So the registered ids ARE the evaluated node set, the universe
            # and the bound over it are unchanged, and no body runs to form them. A hand-built scope
            # whose `nodeOrder` does not name each of its nodes exactly once, and a graph that can
            # grow the listing, take the listing. The ids are `nodeOrder`'s, which keep their string context.
            # Bound above the lambda, so it is decided once per accessor and only by one that
            # opens a round.
            deferred.openRound =
              let
                kinds = checked.kinds or null;
                grows =
                  k:
                  !({ } == k.spawns or { })
                  || !(builtins.all (n: builtins.elem n (k.ntaOnDemand or [ ])) (builtins.attrNames (k.nta or { })));
                roundNodeIds =
                  if
                    (kinds == null || !(builtins.any grows (builtins.attrValues kinds.kinds)))
                    &&
                      builtins.sort builtins.lessThan (map (identifier "allNodeIds") checked.nodeOrder)
                      == builtins.attrNames checked.nodes
                  then
                    checked.nodeOrder
                  else
                    self.allNodeIds;
              in
              nodeId: decl: key:
              let
                eligibleNames = builtins.filter (an: memberEligible runAttributes.${an}) (
                  builtins.attrNames runAttributes
                );
                universe = prelude.concatMap (
                  nid:
                  map (an: {
                    key = deferred.instanceKey nid an;
                    inherit nid an;
                    inherit (runAttributes.${an}) carrier;
                    # The universe's entries are the OTHER demand path a body reaches the substrate
                    # along, so the step is bound to its own instance's node here exactly as the
                    # ordinary application site binds it. A guard live on one path and not the
                    # other would be a claim about half the seam.
                    step = bindStepReader declaredRelation runAttributes.${an}.step;
                  }) eligibleNames
                ) roundNodeIds;
              in
              if !(builtins.any (i: i.key == key) universe) then
                throw "gen-scope: circular instance '${key}' is not in the round's universe — its node is outside the evaluated node set the universe is derived from"
              else if builtins.length universe == 1 then
                deferred.degenerateAscent nodeId decl key
              else
                deferred.runSharedRound {
                  inherit universe;
                  targetKey = key;
                };

            # The degenerate shortcut: a universe of ONE eligible instance is the k = 1 degeneration
            # of the composed rule, and the landed single-attribute behaviour must not move — the
            # own-value exit, the `!ascends` refusal at the first offending step and the derived
            # `h + 1` bound, each with its landed text byte-identical.
            deferred.degenerateAscent =
              nodeId: decl: key:
              let
                inherit (decl.carrier) leq height;
                go =
                  n: prev:
                  let
                    acc = mkAccessor (
                      round
                      // {
                        open = true;
                        members = {
                          ${key} = prev;
                        };
                        qsnap = {
                          ${key} = prev;
                        };
                        level = n + 1;
                        provisional = false;
                      }
                    );
                    next = decl.step acc nodeId prev;
                    ascends = leq prev next;
                  in
                  if ascends && leq next prev then
                    next
                  else if !ascends then
                    throw "gen-scope: circular attribute on '${nodeId}' took a step its declared order does not ascend, at iteration ${toString n} — the step is not monotone on the declared carrier, so the iteration is not a Kleene ascent and no least fixed point is being computed"
                  else if n >= height then
                    throw "gen-scope: circular attribute on '${nodeId}' is still ascending after ${toString (n + 1)} steps, so the declared height of ${toString height} is exceeded — the bound is derived from the declaration, and what this refutes is the declaration rather than an iteration budget"
                  else
                    go (n + 1) next;
              in
              go 0 decl.carrier.bottom;

            # ── THE SHARED ROUND ──
            #
            # A level is a lazy map over the universe whose entry k is k's step under the previous
            # level's accessor; level 0 pins every member at ITS OWN declared bottom. Nix forces only
            # what is demanded, so a level costs exactly the instances the demand transitively forces
            # and NOTHING UNDEMANDED IS EVALUATED — which matters more than economy: forcing an
            # undemanded instance would evaluate a circular attribute at a node its author never
            # meant it for, an error rather than a wasted step. "How a member joins" is Nix's own
            # laziness; there is no member list, no join, no widen, no eq and no maxIter.
            #
            # THE FORCE GATE. Two seats ride EVERY member, on the column the demand actually
            # produced, and they refute DIFFERENT things. Two constraints hold at once and each is
            # a defect without the other: NO UNDEMANDED FORCING — the laziness law above turned on
            # the seats themselves, since a protection that forces an undemanded entry reintroduces
            # at the guard the exact error class the guard exists to remove — and NO SILENT DESCENT
            # ON A MEMBER, since a member that descends unrefused leaves the round returning the
            # Kleene iterate of a step that is not monotone, a fixed point that need not be the
            # least one, at EXIT 0, with nothing downstream looking for it.
            #
            # Pure Nix cannot OBSERVE which entries a demand forced — so nothing here observes it.
            # The demanded set is made TRUE BY CONSTRUCTION instead. Let `D` be the least set of
            # (member, level) entries closed under four rules: (D0) every member at level 0 — the
            # carrier bottoms, a DECLARED value with NO STEP behind it; (D1) the target at every
            # level, which is the demand pass; (D2) read-closure — `(m, j)` in `D` and `m`'s step
            # at level j reading `k` at level j−1 gives `(k, j−1)`, which is Nix's own laziness;
            # and (D3) UPWARD COLUMN CLOSURE — `(m, j)` in `D` and `j < bound` gives `(m, j+1)`.
            # The domain is finite and the rules monotone, so the least such set exists and is
            # reached in at most `|universe| × (bound + 1)` steps. Each member a read reaches has a
            # FIRST DEMANDED LEVEL `f(m)` and a column `{0} ∪ [f(m) … bound]`, decidable from
            # `f(m)` alone WITHOUT FORCING ANYTHING TO DECIDE IT. A SEAT FOR `m` IS LIVE AT
            # TRANSITION `(j−1 → j)` IFF BOTH ENDPOINTS ARE IN `D`, so asking it forces no entry
            # outside `D`; and `D` APPLIES THE STEP OF NO MEMBER THAT NO READ REACHES, because
            # (D1) admits the target, (D2) only what a step reads, (D3) only further levels of
            # members a read already reached, and (D0) admits level 0 without applying a step. The
            # bound's cone rule below and this gate are the same principle at two seats, and they
            # agree on that class by construction.
            #
            # The price, stated rather than dismissed: (D3) forces entries no reader asked for, so
            # a partial step above a member's last read level turns an answer into an abort, and a
            # non-monotone or over-running one there is refused on a transition the natural demand
            # never produced. Both refusals are TRUE OF THE PROGRAM THE GATE RAN — the pair is one
            # the round holds an order over — which is the same sentence that forbids reaching
            # BELOW `f(m)`: there the round holds nothing and could come to hold it only by running
            # steps the program's own demand never ran. One rule, two ends. Transitions strictly
            # below `f(m)` therefore carry no seat, and a lie living wholly inside that prefix is
            # answered: a stated scope, not an incompleteness to be repaired later.
            #
            #   THE HEIGHT SEAT refutes a DECLARATION. The witness is the instance's LONGEST STRICTLY
            #   ASCENDING RUN — extended by a strict ascent, left alone by a quiet level, RESET BY A
            #   DESCENT — because k consecutive strict ascents are a chain of k edges in the
            #   instance's own carrier whatever produced the inputs, where a mere tally of ascents
            #   composes no chain. It needs no membership. Its counter is CARRIED BY THE WALK and
            #   is never a fold down the column: a per-level recurrence has no base case above
            #   level 0, so it reaches every earlier entry INCLUDING entries below `f(m)`, which is
            #   the undemanded forcing above exactly. The walk seeds the counter at 0 at the lowest
            #   transition its seat is live at, so THE COUNTER'S REACH IS THE GATE'S REACH.
            #
            #   THE OUTER SEAT refutes the MEMBER'S STEP, and only where it can construct a pair it
            #   has ordered: at a transition where that member itself descended, its own step is
            #   re-applied to the earlier level's member map CLAMPED ENTRYWISE to the later one —
            #   entrywise, inside each entry's own thunk, so an entry the step never demands is never
            #   compared — with quotients derived against the LATER snapshot raw (the same derivation
            #   at both accessors, so a quotient coordinate contributes nothing to the verdict). The
            #   clamp is FLOORED AT `f(m)`: it never reads below the member's own domain, so at a
            #   walk's first transition — where the earlier snapshot would sit below the walk's
            #   seed — the seat is provisional and no clamp is built. If elsewhere the re-applied
            #   step still does not ascend to the value under test, the step is refuted
            #   outright; where it cannot be established — it raises, or a refusal trips inside the
            #   hybrid — the seat is PROVISIONAL and nothing is refused, because a claim about the
            #   program may be raised only at an input the program produces.
            #
            # At the bound the round asks whether ITS DEMAND CONE has stopped moving RAW: the
            # settlement walk re-derives an in-cone member's final value with every member read
            # routed back through the walk, so the compared set is READ-CLOSED BY CONSTRUCTION and
            # nothing undemanded is ever forced. A cone stationary across two consecutive levels IS a
            # fixed point of the round's deterministic step on everything the answer is computed
            # from — no counting precondition — and any member still moving refuses BY NAME.
            deferred.runSharedRound =
              { universe, targetKey }:
              let
                index = builtins.listToAttrs (
                  map (i: {
                    name = i.key;
                    value = i;
                  }) universe
                );
                budget = builtins.foldl' (a: i: a + i.carrier.height) 0 universe;
                bound = budget + 1;
                bottoms = builtins.listToAttrs (
                  map (i: {
                    name = i.key;
                    value = i.carrier.bottom;
                  }) universe
                );

                levelsRaw = prelude.genList (
                  j:
                  if j == 0 then
                    bottoms
                  else
                    let
                      prev = builtins.elemAt levelsChecked (j - 1);
                      acc = mkAccessor (
                        round
                        // {
                          open = true;
                          members = prev;
                          qsnap = prev;
                          level = j;
                          provisional = j < bound;
                        }
                      );
                    in
                    builtins.listToAttrs (
                      map (i: {
                        name = i.key;
                        value = i.step acc i.nid (prev.${i.key});
                      }) universe
                    )
                ) (bound + 1);

                # THE COLUMN THE SEATS WALK IS NEITHER `levelsChecked` NOR `levelsRaw`. It is a
                # ladder carrying no seat anywhere in its transitive dependency: the same steps
                # over the same universe, chained on ITSELF. `levelsRaw[j + 1]` is built from
                # `levelsChecked[j]`, so a seat riding `levelsChecked[j]` that read level `j + 1`
                # through either ladder would be inside its own thunk and the round would abort
                # `infinite recursion encountered` on the ordinary case — an abort `tryEval` does
                # not contain. This ladder is extensionally identical to `levelsRaw` by induction
                # on j (level 0 is `bottoms` in both, and `levelsChecked` differs from `levelsRaw`
                # by a `seq` alone), so the walk asks the same question about the same column. The
                # second materialization is the price of (D3): an upward walk must read a column
                # seat-free at every level at or above its own seat, and one ladder cannot both be
                # read by the steps (which is what makes laziness the gate) and be seat-free.
                #
                # LEVEL 1 IS SHARED WITH `levelsRaw`, NOT RE-MATERIALIZED. `levelsRaw[1]` is built
                # from `levelsChecked[0]`, and level 0 of the checked ladder IS `bottoms` — no seat
                # rides it — so `levelsRaw[1]` carries no seat in its transitive dependency and is
                # a legal seed. The seed LEVEL is load-bearing, not a convenience: `levelsRaw[j]`
                # for j ≥ 2 is built from `levelsChecked[j − 1]`, which carries every member's
                # seat, and a ladder seeded there re-enters its own seat's walk — `infinite
                # recursion encountered`, uncatchable. The per-process suite pins that boundary
                # (`ci/tests-process-cells.nix`, arm `hctl2`): if a later revision ever seats
                # level 0, this seed becomes that shape, and the control is what says so loudly.
                # The second materialization therefore starts at level 2.
                shadow = prelude.genList (
                  j:
                  if j == 0 then
                    bottoms
                  else if j == 1 then
                    builtins.elemAt levelsRaw 1
                  else
                    let
                      prev = builtins.elemAt shadow (j - 1);
                      acc = mkAccessor (
                        round
                        // {
                          open = true;
                          members = prev;
                          qsnap = prev;
                          level = j;
                          provisional = j < bound;
                        }
                      );
                    in
                    builtins.listToAttrs (
                      map (i: {
                        name = i.key;
                        value = i.step acc i.nid (prev.${i.key});
                      }) universe
                    )
                ) (bound + 1);

                # EVERY member's entry carries its own seat, and the seat rides the ENTRY — so
                # laziness IS the gate: a member's seat runs when, and only when, that member's
                # entry at that level is read. Nothing enumerates the demanded set; the demand
                # enumerates itself.
                levelsChecked = prelude.genList (
                  j:
                  if j == 0 then
                    bottoms
                  else
                    builtins.mapAttrs (k: v: builtins.seq (checkAt j k) v) (builtins.elemAt levelsRaw j)
                ) (bound + 1);

                # (D3), realized by the seat itself as an UPWARD WALK from the entry's own level to
                # the bound, under the shared bounded-iteration discipline — so the walk's
                # ITERATION is bounded and is never a self-applying recursion. At each transition
                # it carries the previous value and the run counter and asks the two seats.
                #
                # `j0` is the lowest transition the seat is live at. For an entry at level 1 that
                # is `(0 → 1)`, which (D0) supplies at NO STEP COST — level 0 is `bottoms`. Above
                # that the walk never looks below its own entry level: seeding at `j − 1` in
                # general would reach `(m, f(m) − 1)`, a step-computed entry outside `D`, which is
                # the undemanded forcing one level deep. A later re-entry seeds at its own higher
                # level and can only UNDER-count, so it adds no false refusal.
                #
                # `j0` also FLOORS THE OUTER SEAT'S CLAMP: `outerCheck` receives the seed and
                # short-circuits any transition whose earlier snapshot (`j − 2`) would sit below
                # it, so the clamp never reads below the member's own domain either. A re-entry
                # walk thereby loses only its own first transition's refinement — vacuous inside
                # the domain — the same under-counting posture as the run counter above.
                checkAt =
                  j: k:
                  let
                    i = index.${k};
                    inherit (i.carrier) leq;
                    j0 = if j == 1 then 0 else j;
                    advance =
                      st:
                      let
                        jj = st.j + 1;
                        b = (builtins.elemAt shadow jj).${k};
                        r =
                          if leq st.prev b && !leq b st.prev then
                            st.runs + 1
                          else if !leq st.prev b then
                            0
                          else
                            st.runs;
                      in
                      builtins.seq (heightCheck jj i r) (
                        builtins.seq (outerCheck j0 jj i st.prev b) {
                          j = jj;
                          prev = b;
                          runs = r;
                        }
                      );
                  in
                  prelude.iterateBounded forceFields advance {
                    j = j0;
                    prev = (builtins.elemAt shadow j0).${k};
                    runs = 0;
                  } (prelude.genList (x: x) (bound - j0));

                heightCheck =
                  j: i: r:
                  if r > i.carrier.height then
                    let
                      blame = blameAt j i;
                      base = "gen-scope: circular attribute on '${i.nid}' is still ascending after ${toString r} steps, so the declared height of ${toString i.carrier.height} is exceeded — the bound is derived from the declaration, and what this refutes is the declaration rather than an iteration budget";
                    in
                    throw (
                      if blame == [ ] then
                        base
                      else
                        base + " (the still-moving members its step reads: ${builtins.toJSON blame})"
                    )
                  else
                    true;

                # THE FAILURE-PATH PASS — run only when refusing, so its cost lands on the error path
                # alone. It poisons one universe instance at a time and reads the answer off whether
                # the failing step survives: a LOWER bound on the read set, which is honest for a
                # blame set (under-approximation is a shorter list, and the text never reads as a
                # completeness claim). Where the pass cannot observe — anything in it dies — the
                # refusal declares itself partial by naming no blame set at all.
                blameAt =
                  j: i:
                  let
                    prevRaw = builtins.elemAt shadow (j - 1);
                    curRaw = builtins.elemAt shadow j;
                    others = builtins.filter (k2: k2 != i.key) (builtins.attrNames index);
                    reads =
                      k2:
                      let
                        poisoned = prevRaw // {
                          ${k2} = throw "gen-scope: failure-path poison";
                        };
                        accP = mkAccessor (
                          round
                          // {
                            open = true;
                            members = poisoned;
                            qsnap = poisoned;
                            level = j;
                            provisional = false;
                          }
                        );
                      in
                      !(builtins.tryEval (builtins.seq (i.step accP i.nid (poisoned.${i.key})) true)).success;
                    moving = k2: prevRaw.${k2} != curRaw.${k2};
                    blame = builtins.filter (k2: reads k2 && moving k2) others;
                    attempt = builtins.tryEval (builtins.deepSeq blame blame);
                  in
                  if attempt.success then attempt.value else [ ];

                # THE CLAMP IS FLOORED AT THE WALK'S OWN SEED. The guard generalizes the old
                # `j < 2` — which guarded exactly the first transition of a walk seeded at 0, and
                # to which this reduces literally at `j0 = 0` — to THIS walk's first transition:
                # at `j = j0 + 1` the earlier snapshot would be `shadow[j0 − 1]`, below the
                # member's own domain, and the seat never reads below the domain. Inside the
                # domain the first transition has nothing to refine against anyway: the only
                # in-domain candidate for the lower snapshot is `shadow[j0]` itself, a clamp of a
                # level to itself is that level, and the re-applied step reproduces the value
                # under test — so the seat is PROVISIONAL there by construction, no refusal is
                # withdrawn that the domain could have established, and a real first-transition
                # descent is caught by the later transitions' clamps, the settlement walk, or the
                # height seat.
                outerCheck =
                  j0: j: i: vprev: vk:
                  if j - 2 < j0 then
                    true
                  else
                    let
                      inherit (i.carrier) leq;
                      p1 = builtins.elemAt shadow (j - 1);
                      p2 = builtins.elemAt shadow (j - 2);
                      est = builtins.tryEval (leq vprev vk);
                    in
                    if !est.success || est.value then
                      true
                    else
                      # The probe's two halves come from DIFFERENT levels by design, so the
                      # accessor can serve a coordinate combination the program's own
                      # trajectory never produces — and there the re-applied step may demand
                      # an instance nothing on the trajectory reads (SM§2.4a's EXISTENCE
                      # axis). A fault forced only at that combination can die on a channel
                      # `tryEval` does not catch — division by zero, deep recursion — so the
                      # abort is uncatchable BY SUBSTRATE, and this context is what keeps it
                      # from being ANONYMOUS: the death carries the seat, the instance, and
                      # the coordinate, joining the refusal vocabulary even where no refusal
                      # value can be returned.
                      builtins.addErrorContext
                        "gen-scope: the outer seat is re-applying the walked member's step on '${i.nid}' at a constructed clamped pair, probing the descent it detected at iteration ${toString (j - 1)} — a coordinate combination the program's own trajectory does not produce, where the step may demand an entry nothing on the trajectory reads"
                        (
                          let
                            star = builtins.mapAttrs (
                              k2: _:
                              let
                                lo = p2.${k2};
                                hi = p1.${k2};
                              in
                              if index.${k2}.carrier.leq lo hi then lo else hi
                            ) bottoms;
                            accStar = mkAccessor (
                              round
                              // {
                                open = true;
                                members = star;
                                qsnap = p1;
                                level = j;
                                provisional = false;
                              }
                            );
                            attempt = builtins.tryEval (i.step accStar i.nid (star.${i.key}));
                          in
                          if !attempt.success then
                            true
                          else if !(leq attempt.value vk) then
                            throw "gen-scope: circular attribute on '${i.nid}' took a step its declared order does not ascend, at iteration ${toString (j - 1)} — the step is not monotone on the declared carrier, so the iteration is not a Kleene ascent and no least fixed point is being computed"
                          else
                            true
                        );

                # The demand pass: the round's own demand is the target's entry at every level, in
                # order, as a bounded iteration under the shared forcing discipline — never a
                # self-applying recursion, whose frame cost would lose the catchable blame at exactly
                # the depth the blame exists for.
                demandPass = prelude.iterateBounded forceFields (
                  st: builtins.seq (builtins.elemAt levelsChecked st.j).${targetKey} { j = st.j + 1; }
                ) { j = 1; } (prelude.genList (x: x) bound);

                # The settlement walk at the bound.
                priorRaw = builtins.elemAt levelsRaw (bound - 1);
                settleWalk =
                  visited: key:
                  let
                    i = index.${key};
                    accS = mkAccessor (
                      round
                      // {
                        open = true;
                        members = builtins.mapAttrs (
                          k2: v: if builtins.elem k2 visited then v else builtins.seq (settleWalk (visited ++ [ k2 ]) k2) v
                        ) priorRaw;
                        qsnap = priorRaw;
                        level = bound;
                        provisional = false;
                      }
                    );
                    b = i.step accS i.nid (priorRaw.${key});
                  in
                  if b != priorRaw.${key} then
                    throw "gen-scope: a shared circular round is still moving at its derived bound: instance '${key}' takes a step across levels ${toString (bound - 1)} and ${toString bound} that its declared order cannot separate from movement, against the composed bound ${toString bound} (the sum of the declared heights over the round's universe, plus one). The bound is a theorem over the declared carriers, so what this refutes is a declaration — a carrier said `quotient = false` of an order too coarse to settle the states it serves. Declare a finer carrier."
                  else
                    true;
              in
              builtins.seq (demandPass) (
                builtins.seq (settleWalk [ targetKey ] targetKey) (builtins.elemAt levelsRaw bound).${targetKey}
              );

            deferred.wrapChild =
              childNode:
              childNode
              // {
                # THE LIFETIME RULE: a round's memo is reachable only through the round's own
                # accessor. While a round is open the co-located cache refuses by name rather than
                # serving — the alternative measured is a silent wrong answer from a snapshot the
                # round has left behind; `self.get` on the same instance is unaffected and serves the
                # round's current level.
                _eval =
                  if round.open then
                    builtins.mapAttrs (
                      attrName: _:
                      throw "gen-scope: the `_eval` cache for '${attrName}' on '${childNode.id or "<child>"}' is not readable inside an open circular round — a round's memo lives on the round's own accessor, and a value cached here would be an approximation wearing a final value's clothes. Read through `self.get`, which serves the round's current level."
                    ) runAttributes
                  else
                    builtins.mapAttrs (evalAttr null childNode.id) runAttributes;
              }
              # An armed body is handed the record as authored, never this wrapper (`bindReader`), so a
              # field added here is absent from a body's view by construction. Unarmed, nothing is added.
              // (if declaredRelation == null then { } else { raw = childNode; });
            # Armed, beside the per-root evaluators, one armed reader per root, shared by every
            # attribute body of that root, so a root's bodies do not each build the closed record (a
            # child's reader is built per application). It is a field of the armed value rather than
            # a binding of its own, so an unarmed accessor binds nothing for it.
            rootEval =
              if declaredRelation == null then
                prelude.mapAttrs (id: _: builtins.mapAttrs (evalAttr null id) runAttributes) roots
              else
                {
                  own = prelude.mapAttrs (id: _: builtins.mapAttrs (evalAttr null id) runAttributes) roots;
                  reader = builtins.mapAttrs (
                    id: _:
                    if runAttributes ? ${ntaChannel} then
                      bindReader declaredRelation (
                        self
                        // {
                          getNta = deferred.getNtaAt (self._childSet id ntaChannel) id;
                          ntaCursor = deferred.cursorAt (self._childSet id ntaChannel) id;
                        }
                      ) id
                    else
                      bindReader declaredRelation self id
                  ) roots;
                };

            # Resolve a node by ID.
            # Roots: direct lookup. Non-roots: via parseParent or generic walk.
            deferred.resolveNode =
              id:
              let
                nta = ntaTarget (checked.kinds or null) checked.nodes runAttributes self id;
              in
              if roots ? ${id} then
                roots.${id}
              else if nta != null then
                ntaLookup id nta
              else if round ? trialNode then
                round.trialNode id
              else if parseParent != null then
                let
                  parentId = parseParent id;
                in
                if parentId == null then deferred.resolve.found id else deferred.resolve.under id parentId
              else
                deferred.resolve.found id;

            # Resolution of a grown node, and the refusal of one id spawned by two hosts.
            deferred.resolve =
              let
                # The reader of a node whose record is in hand: its child channels are read from that record.
                holding =
                  pid: n:
                  if round.open || roots ? ${pid} then
                    self
                  else
                    self
                    // {
                      node = tid: if tid == pid then n else self.node tid;
                      get =
                        tid: a:
                        if tid == pid && n ? _eval && runAttributes ? ${a} then
                          if attrClass.${a} == 2 then n._eval.${a}.nodes else n._eval.${a}
                        else
                          self.get tid a;
                      _childSet =
                        tid: a:
                        if tid == pid && runAttributes ? ${a} then
                          builtins.addErrorContext "evaluating '${a}' on '${pid}'" (n._eval.${a} or (self._childSet tid a))
                        else
                          self._childSet tid a;
                    };
              in
              (import ./grown-node.nix).resolve rec {
                inherit self parseParent;
                validated =
                  hostId: own: raw:
                  (spawnFrom checked.kinds checked.nodes {
                    record = _: own;
                    _spawnRaw = raw;
                  } hostId).nodes;
                nodes = roots;
                spawnedAt =
                  pid: n:
                  let
                    all = (holding pid n)._childSet pid spawnChannel;
                  in
                  (all.raw or all).nodes;
                grownAt =
                  pid: n:
                  if runAttributes ? ${ntaChannel} then
                    structural.flattenChildren ntaChannel (ntaEnumerated childRecords.onDemand (holding pid n) pid)
                  else
                    { };
                kinds = if runAttributes ? ${spawnChannel} then checked.kinds.kinds else { };
                inherit
                  decodeNta
                  identifier
                  isCircularDecl
                  ;
                namesHandle = host: reader: spawnHandle (bindReader declaredRelation reader host);
                trialReader = trialNode: mkAccessor (round // { inherit trialNode; });
                ntaHolds =
                  t:
                  runAttributes ? ${ntaChannel}
                  &&
                    (import ./grown-node.nix).holds structural.ntaCandidatesMarker (self._childSet t.host ntaChannel)
                      t;
                channelOf = host: self._childSet host spawnChannel;
                # Named as the lookup is: the cost plane counts resolutions by this name.
                resolveNode =
                  id:
                  if roots ? ${id} || decodeNta id != null then
                    self.node id
                  else if parseParent == null then
                    deferred.resolve.first id
                  else
                    let
                      parentId = parseParent id;
                    in
                    if parentId == null then deferred.resolve.first id else deferred.resolve.under id parentId;
              }
              // {
                # A spawned child is read through its own record, as an `nta` child is (`evalAttr`): its host
                # is known, so a read of its own id asks no other host and no `parseParent`.
                wrapSpawned =
                  id: childNode:
                  if round.open then
                    deferred.wrapChild childNode
                  else
                    let
                      own = self // {
                        node = tid: if tid == id then wrapped else self.node tid;
                        get =
                          tid: a:
                          if tid == id && runAttributes ? ${a} && !(isQuotientDecl runAttributes.${a}) then
                            if attrClass.${a} == 2 then wrapped._eval.${a}.nodes else wrapped._eval.${a}
                          else
                            self.get tid a;
                        _childSet =
                          tid: a: if tid == id && runAttributes ? ${a} then wrapped._eval.${a} else self._childSet tid a;
                        _childRecords =
                          tid: if tid == id then (childRecords.strict own id).nodes else self._childRecords tid;
                        _childOrder =
                          tid: if tid == id then (childRecords.strict own id).nodeOrder else self._childOrder tid;
                        ${if runAttributes ? ${ntaChannel} then "getNta" else null} =
                          deferred.getNtaAt wrapped._eval.${ntaChannel}
                            id;
                        ${if runAttributes ? ${ntaChannel} then "ntaCursor" else null} =
                          deferred.cursorAt wrapped._eval.${ntaChannel}
                            id;
                      };
                      wrapped = deferred.wrapChild childNode // {
                        _eval = builtins.mapAttrs (evalAttr own id) runAttributes;
                      };
                    in
                    wrapped;
              };

            # The materialization walk itself, before it is collapsed into an attrset. Both
            # `allNodes` and `allNodeIds` are projections of this ONE list, so a consumer that
            # wants the node set AND its order pays for a single walk.
            #
            # Two-phase membership-aware walk:
            # 1. `walkTree` walks roots and pure spawned/`nta` subtrees without visited-set overhead
            #    while no node selects a registered vertex (`roots ? ${cidKey}`), returning `null`
            #    at the first registered-reference edge.
            # 2. If any root hits `null` at index `split`, `expandFrom` seeds `seen0` once from the
            #    already-walked prefix roots and runs one `graph.expandPreorder` pass over the tail.
            #    Inside `expandFrom`, contiguous tree-only non-root child runs emit as ordered chunk
            #    payloads so spawned/`nta` leaf runs never pay per-leaf `genericClosure` overhead,
            #    while registered vertices and `nta` nodes dedup first-occurrence-wins and spawned
            #    frames stay unkeyed (`null`) so two-host collision checks still fire.
            deferred.walkOrder =
              order:
              let
                walkReader =
                  id: n:
                  let
                    rd = self // {
                      get =
                        tid: a:
                        if tid == id && !round.open && n ? _eval && runAttributes ? ${a} then
                          if attrClass.${a} == 2 then n._eval.${a}.nodes else n._eval.${a}
                        else
                          self.get tid a;
                      _childSet =
                        tid: a:
                        if tid == id && !round.open && n ? _eval && runAttributes ? ${a} then
                          n._eval.${a}
                        else
                          self._childSet tid a;
                      node = tid: if tid == id then n else self.node tid;
                    };
                  in
                  rd;

                walkTree =
                  from: id: n:
                  let
                    rd = walkReader id n;
                    all = childRecords.lenient rd id;
                    cids = (all.raw or all).nodeOrder;
                  in
                  if cids == [ ] then
                    [
                      {
                        name = id;
                        value = n;
                      }
                    ]
                  else if builtins.any (cid: roots ? ${identifier "allNodeIds" cid}) cids then
                    null
                  else
                    let
                      ntaKids =
                        if runAttributes ? ${ntaChannel} then
                          structural.flattenChildren ntaChannel (ntaEnumerated childRecords.onDemand rd id)
                        else
                          { };
                      childLists = map (walkNonRootChild from id all ntaKids) cids;
                    in
                    if builtins.any (x: x == null) childLists then
                      null
                    else
                      [
                        {
                          name = id;
                          value = n;
                        }
                      ]
                      ++ builtins.concatLists childLists;

                walkNonRootChild =
                  from: id: all: ntaKids: cid:
                  let
                    cidKey = identifier "allNodeIds" cid;
                  in
                  if ntaKids ? ${cidKey} then
                    walkTree [
                      from
                      ntaChannel
                      cid
                    ] cid ntaKids.${cidKey}
                  else
                    let
                      placed = if parseParent == null then null else parseParent cid;
                      below = walkTree [
                        from
                        spawnChannel
                        cid
                      ] cid (all.raw or all).nodes.${cidKey};
                      child = deferred.resolve.record cid;
                    in
                    if placed == null then
                      if below == null then
                        null
                      else
                        [ (builtins.head below // { spawnedBy = { inherit id from; }; }) ] ++ builtins.tail below
                    else if placed == id then
                      below
                    else if child.parent == id then
                      walkTree [
                        from
                        spawnChannel
                        cid
                      ] cid child
                    else
                      (import ./grown-node.nix).refuse cid id child.parent;

                expandFrom =
                  seen0: remOrder:
                  builtins.concatLists
                    (graph.expandPreorder
                      {
                        inherit seen0;
                        emit = _frame: payload: payload.chunk;
                        resolve =
                          frame:
                          if frame.isChunk then
                            {
                              chunk = frame.entries;
                              children = [ ];
                            }
                          else
                            let
                              placed = if !frame.isSpawn || parseParent == null then null else parseParent frame.id;
                              child = deferred.resolve.record frame.id;
                              n =
                                if !frame.isSpawn then
                                  frame.n
                                else if placed == null || placed == frame.hostId then
                                  frame.rawNode
                                else if child.parent == frame.hostId then
                                  child
                                else
                                  (import ./grown-node.nix).refuse frame.id frame.hostId child.parent;
                              from =
                                if frame.isSpawn then
                                  [
                                    frame.hostFrom
                                    spawnChannel
                                    frame.id
                                  ]
                                else
                                  frame.from;
                              id = frame.id;
                              rd = walkReader id n;
                              all = childRecords.lenient rd id;
                              cids = (all.raw or all).nodeOrder;
                              entry = {
                                name = id;
                                value = n;
                              }
                              // (
                                if frame.isSpawn && placed == null then
                                  {
                                    spawnedBy = {
                                      id = frame.hostId;
                                      from = frame.hostFrom;
                                    };
                                  }
                                else
                                  { }
                              );
                            in
                            if cids == [ ] then
                              {
                                chunk = [ entry ];
                                children = [ ];
                              }
                            else
                              let
                                ntaKids =
                                  if runAttributes ? ${ntaChannel} then
                                    structural.flattenChildren ntaChannel (ntaEnumerated childRecords.onDemand rd id)
                                  else
                                    { };
                                hasDirectRoot = builtins.any (cid: roots ? ${identifier "allNodeIds" cid}) cids;
                                pureKids =
                                  if hasDirectRoot then
                                    null
                                  else
                                    let
                                      ls = map (walkNonRootChild from id all ntaKids) cids;
                                    in
                                    if builtins.any (x: x == null) ls then null else ls;
                              in
                              if pureKids != null then
                                {
                                  chunk = [ entry ] ++ builtins.concatLists pureKids;
                                  children = [ ];
                                }
                              else
                                let
                                  unconsRev =
                                    c:
                                    let
                                      items = builtins.genericClosure {
                                        startSet =
                                          if c == null then
                                            [ ]
                                          else
                                            [
                                              {
                                                key = 0;
                                                inherit c;
                                              }
                                            ];
                                        operator =
                                          x:
                                          if x.c.t == null then
                                            [ ]
                                          else
                                            [
                                              {
                                                key = x.key + 1;
                                                c = x.c.t;
                                              }
                                            ];
                                      };
                                      len = builtins.length items;
                                    in
                                    builtins.genList (i: (builtins.elemAt items (len - 1 - i)).c.h) len;
                                  flushPending =
                                    frames: pending:
                                    if pending == null then
                                      frames
                                    else
                                      {
                                        h = {
                                          isChunk = true;
                                          entries = builtins.concatLists (unconsRev pending);
                                        };
                                        t = frames;
                                      };
                                  grouped =
                                    builtins.foldl'
                                      (
                                        st: cid:
                                        let
                                          cidKey = identifier "allNodeIds" cid;
                                        in
                                        if roots ? ${cidKey} then
                                          {
                                            frames = {
                                              h = {
                                                isChunk = false;
                                                isSpawn = false;
                                                id = cid;
                                                from = [ cid ];
                                                n = self.node cid;
                                              };
                                              t = flushPending st.frames st.pending;
                                            };
                                            pending = null;
                                          }
                                        else
                                          let
                                            treeRes = walkNonRootChild from id all ntaKids cid;
                                          in
                                          if treeRes != null then
                                            {
                                              inherit (st) frames;
                                              pending = {
                                                h = treeRes;
                                                t = st.pending;
                                              };
                                            }
                                          else if ntaKids ? ${cidKey} then
                                            {
                                              frames = {
                                                h = {
                                                  isChunk = false;
                                                  isSpawn = false;
                                                  id = cid;
                                                  from = [
                                                    from
                                                    ntaChannel
                                                    cid
                                                  ];
                                                  n = ntaKids.${cidKey};
                                                };
                                                t = flushPending st.frames st.pending;
                                              };
                                              pending = null;
                                            }
                                          else
                                            {
                                              frames = {
                                                h = {
                                                  isChunk = false;
                                                  isSpawn = true;
                                                  id = cid;
                                                  hostId = id;
                                                  hostFrom = from;
                                                  rawNode = (all.raw or all).nodes.${cidKey};
                                                };
                                                t = flushPending st.frames st.pending;
                                              };
                                              pending = null;
                                            }
                                      )
                                      {
                                        frames = null;
                                        pending = null;
                                      }
                                      cids;
                                  finalFrames = flushPending grouped.frames grouped.pending;
                                in
                                {
                                  chunk = [ entry ];
                                  children = unconsRev finalFrames;
                                };
                      }
                      {
                        roots = map (id: {
                          isChunk = false;
                          isSpawn = false;
                          inherit id;
                          from = [ id ];
                          n = self.node id;
                        }) remOrder;
                        key = frame: if frame.isChunk || frame.isSpawn then null else identifier "allNodeIds" frame.id;
                        edges = payload: payload.children;
                      }
                    ).nodes;

                nOrder = builtins.length order;
                parts = map (rid: walkTree [ rid ] rid (self.node rid)) order;
                split = builtins.foldl' (
                  found: i:
                  if found != null then
                    found
                  else if builtins.elemAt parts i == null then
                    i
                  else
                    null
                ) null (builtins.genList (i: i) nOrder);
              in
              if split == null then
                builtins.concatLists parts
              else
                let
                  prefixEntries = builtins.concatLists (builtins.genList (j: builtins.elemAt parts j) split);
                  seen0 = builtins.listToAttrs (
                    builtins.genList (j: {
                      name = identifier "allNodeIds" (builtins.elemAt order j);
                      value = true;
                    }) split
                  );
                  remOrder = builtins.genList (j: builtins.elemAt order (split + j)) (nOrder - split);
                in
                prefixEntries ++ expandFrom seen0 remOrder;
            deferred.walkEntries =
              if runAttributes ? ${spawnChannel} then
                deferred.fullWalk checked.nodeOrder
              else
                deferred.walkOrder checked.nodeOrder;
            deferred.fullWalk =
              order:
              let
                es = deferred.soleHosts (deferred.walkOrder order);
              in
              builtins.seq deferred.resolve.certain es;
            # One spawned id taken from two hosts is refused. `catAttrs` first: it allocates no thunk, and
            # answers empty where nothing spawned was taken from its host.
            deferred.soleHosts =
              es: if builtins.catAttrs "spawnedBy" es == [ ] then es else (import ./grown-node.nix).soleHosts es;

            # THE QUOTIENT TEST is the declaration's own `kind` and `carrier.quotient`, read in place at
            # each site through `runAttributes` rather than bound, so an evaluation allocates nothing for
            # it. Every site writes it in ONE spelling, and `ci/tests/quotient-in-place.nix` pins the
            # spelling, its site count and each site's behaviour. A reader of the `nta` channel alone
            # (a child's `getNta`, the walk's reader) carries no copy: that channel is never circular.
            # `effectiveAttributes` yields one node-independent attribute set, so the test is total over
            # every attribute an accessor can name: `isQuotientDecl` at a declared name (a function and a malformed carrier are
            # `false` there), and `false` at an undeclared one.

            # `walkEntries` carry each id as it was written, so `allNodeIds` answers it with its context;
            # the node MAP they become is keyed by the id's text.
            deferred.byKey =
              es: prelude.listToAttrs (map (e: e // { name = identifier "allNodes" e.name; }) es);

            # A visit is private to one id. Only ordinary class-3 attributes can
            # use its memo. Circular declarations keep the public quotient checks.
            deferred.visit =
              id:
              if roots ? ${id} then
                self
              else
                let
                  n = self.node id;
                in
                {
                  node = _: n;
                  get =
                    _: a:
                    if (attrClass.${a} or 0) != 3 || isCircularDecl runAttributes.${a} then
                      self.get id a
                    else
                      builtins.addErrorContext "evaluating '${a}' on '${id}'" (n._eval.${a} or (self.get id a));
                };
            # The demand both accessors delegate to, kept off the record: a third published demand
            # form would stand outside the two-form contract. `who` names the entry the caller used.
            # The refusal sits OUTSIDE the error context, because that context renders the id.
            demand =
              who: callerId: attrName:
              let
                id = identifier who callerId;
              in
              # The identifier is decided by the assertion's test, outside the frame; `assert` evaluates
              # its body in place, where `seq` would allocate it.
              assert builtins.isString id;
              (builtins.addErrorContext "evaluating '${attrName}' on '${id}'" (
                if !(runAttributes ? ${attrName}) then
                  throw (unknownAttribute id attrName)
                else if (if declaredRelation == null then rootEval else rootEval.own) ? ${id} then
                  (if declaredRelation == null then rootEval else rootEval.own).${id}.${attrName}
                else
                  let
                    n = self.node id;
                  in
                  # While a round is open the co-located cache is not consulted — its fields refuse
                  # by construction (the lifetime rule at `wrapChild`) — and the demand routes
                  # through the guarded per-attribute evaluator instead.
                  if !round.open && n ? _eval then
                    n._eval.${attrName}
                  else
                    evalAttr null id attrName runAttributes.${attrName}
              ));

          in
          {
            node = id: deferred.resolveNode (identifier "self.node" id);

            # The two demand forms over one demand. Each refuses by name, BEFORE evaluating
            # anything, on the declarations the other one serves.
            get =
              id: attrName:
              if
                (runAttributes.${attrName}.kind or null) == "circular"
                && (runAttributes.${attrName}.carrier.quotient or null) == true
              then
                builtins.seq (identifier "self.get" id) (throw (rawOnQuotient id attrName))
              else
              # The projection is written in place on the declaration's class, so a read allocates
              # nothing for it.
              if (attrClass.${attrName} or 0) == 2 then
                (demand "self.get" id attrName).nodes
              else if attrName == ntaChannel then
                # The `nta` channel as `get` presents it: a CANDIDATE GROUP reads as a closed group's key set where it
                # is complete (its members), and as a refusal by its stated reason where it is incomplete, so no
                # reader of the raw channel takes a candidate record's own fields for child keys or an incomplete
                # group for all its children. By-key reads (`ntaTarget`, `getNta`) read the product as built. Lazy per
                # group: a closed group is handed through unread. Written in place at both `get` sites rather than as a
                # shared binding: a named binding is one more thunk allocated on every load.
                builtins.mapAttrs (
                  name:
                  (import ./indexed.nix).presentGroups (
                    group: g:
                    if (g._type or null) != structural.ntaCandidatesMarker then
                      g
                    else if g.incomplete != null then
                      throw "gen-scope.nta: a read of ${ntaChannel} reached group '${group}' of NTA '${name}', a candidate group whose children are not all representable: ${g.incomplete}"
                    else
                      g.members
                  )
                ) (demand "self.get" id attrName)
              else
                demand "self.get" id attrName;
            # The record behind a child channel, for `childRecordsOf` only. It is `get`'s demand, and
            # its refusals name `self.get`, the entry a caller wrote.
            _childSet = id: attrName: demand "self.get" id attrName;
            getRepresentative =
              id: attrName:
              if
                (runAttributes ? ${attrName})
                && !(
                  (runAttributes.${attrName}.kind or null) == "circular"
                  && (runAttributes.${attrName}.carrier.quotient or null) == true
                )
              then
                builtins.seq (identifier "self.getRepresentative" id) (throw (repOnNonQuotient id attrName))
              else
                demand "self.getRepresentative" id attrName;

            # A body's reader binds this to its node (`applyAttr`); unbound, it refuses by name.
            getNta = ntaUnbound;
            ntaCursor = cursorUnbound;
            # An `nta` child's reader binds this to its host (`evalAttr`); every other reader
            # inherits the refusal from here.
            getHostAt = hostAtUnbound;

            # --- Tier 2: Materialization (forces evaluation, memoized) ---

            # Internal: walk children/derived-children from a node.
            _walkFrom = {
              # Both walks retain a node within a visit. Keep the reader on
              # the private walker so ordinary reads allocate neither.
              __functor = _: id: deferred.walkOrder [ id ];
              # Only the ordinary evaluator can retain a closed child's memo. An overlay
              # replacing either operation must still see every call through that operation.
              retain =
                supplied:
                if
                  round.open
                  || !(runAttributes ? ${spawnChannel})
                  || builtins.unsafeGetAttrPos "get" self == null
                  || builtins.unsafeGetAttrPos "get" supplied != builtins.unsafeGetAttrPos "get" self
                  || builtins.unsafeGetAttrPos "node" supplied != builtins.unsafeGetAttrPos "node" self
                then
                  null
                else
                  {
                    inherit roots;
                    inherit (deferred) visit;
                  };

            };

            # Internal: the composed child-record read — `children` with the spawn channel's half —
            # published under one name so the sibling query and resolver modules can reach it. They
            # receive only this accessor, and the guard that makes the composition safe on a
            # kindless scope (`attributes ? "derived-children"`) is a test on the running attribute
            # set, which is not in scope there — so the composition is expressible here and nowhere
            # they could spell it. The demanding (strict) arm: every caller asks ONE id for its
            # records, so the `children` half is exactly the guarded `get` and the refusal axis
            # does not move.
            _childRecords = id: (childRecords.strict self id).nodes;
            _childOrder = id: (childRecords.strict self id).nodeOrder;

            # Full tree materialization. Forces all children attributes recursively.
            # O(n) — each node computed once. Use for gen-graph global ops, diagrams.
            # An attrset is a SET: `attrNames` on it answers in bytewise codepoint order, and the
            # order the walk found the nodes in is not recoverable from this value. Consumers
            # that need that order read `allNodeIds`.
            allNodes = deferred.byKey deferred.walkEntries;

            # The SAME node set as `allNodes`, as an ORDERED list of ids in MATERIALIZATION
            # order: root order, then pre-order depth-first through `children` /
            # `derived-children`, so a subtree is contiguous and a parent precedes its
            # descendants. This is the survey order a gather or a reverse reference attribute is
            # defined over — contributions combine in a traversal order of the tree, not in a
            # codepoint order of node names. The rule is this library's own and is argued at
            # `lib/calculus.nix`'s converse from the duality with the outbound walk; the citation it
            # once carried ("Hedin & Magnusson 2003 inter-type declarations; Sloane 2010 §7
            # collection attributes") named nothing in either paper — see that comment for the
            # measurements.
            #
            # Two tie-breaks, declared because a declared order is the whole point:
            #
            # 1. SIBLINGS follow their PRODUCTION ORDER: each child channel carries the order its
            #    producer wrote (`childSetOf`: a list's order, or an attribute set's names in
            #    bytewise codepoint order, `[ "1" "A" "_b" "a" "z" ]`), and `_walkFrom` descends
            #    `childRecordsOf`'s `nodeOrder`. ROOTS follow `checked.nodeOrder`, the
            #    declaration-ordered vertex list `mkRoots` returns beside the node set
            #    (`lib/graph.nix` carries vertices as a LIST, and `lib/build-nodes.nix` keeps that
            #    order rather than leaving it to be `attrNames`' residue), so a flat scope answers
            #    exactly as it was written and so does a builder that returns a list.
            #
            # 2. A node's producers compose IN BLOCKS, never interleaved by id: the `children` half
            #    (selected, registered nodes), then each spawn kind in the host kind's `below` order
            #    (the declared, ordered right-hand side of its production), then the enumerated
            #    `nta` children in their flattened map's order. Declared nodes precede derived
            #    ones as strata do; `nta` last is a stated convention, since `nta` adds no `below`
            #    entry for `below` to place it by.
            #
            # Repeats are dropped FIRST-OCCURRENCE-WINS, the same rule `listToAttrs` applies to
            # `allNodes`, so `allNodeIds` is exactly `attrNames allNodes` as a set. A node
            # reached both as a root and as another root's child is common (`mkRoots` makes
            # every vertex a root), so the walk really does repeat. The dedup is index-based —
            # one `listToAttrs` recording first positions, one pass reading them back — because
            # a fold carrying a `seen` attrset copies that attrset per node (quadratic) and
            # recurses once per node (Nix's call-depth ceiling), and this is an O(n) surface.
            allNodeIds =
              let
                names = map (e: e.name) deferred.walkEntries;
                n = builtins.length names;
                firstAt = prelude.listToAttrs (
                  prelude.genList (i: {
                    name = identifier "allNodeIds" (builtins.elemAt names i);
                    value = i;
                  }) n
                );
              in
              prelude.concatMap (
                i:
                let
                  nodeId = builtins.elemAt names i;
                in
                prelude.optional (firstAt.${identifier "allNodeIds" nodeId} == i) nodeId
              ) (prelude.genList (i: i) n);

            # Selective materialization: forces only nodes matching a predicate.
            # Predicate receives structural node data. Descends into ALL children
            # but only INCLUDES matching nodes in the result.
            # O(n) walk but result size ≤ matching nodes.
            allNodesWhere =
              pred:
              deferred.byKey (
                builtins.filter (e: pred e.value) (
                  if runAttributes ? ${spawnChannel} then
                    deferred.fullWalk (builtins.attrNames roots)
                  else
                    deferred.walkOrder (builtins.attrNames roots)
                )
              );

            # Subtree materialization: forces only the subtree rooted at a given node.
            # O(subtree size). Does not touch nodes outside the subtree.
            subtreeOf = rootId: deferred.byKey (deferred.soleHosts (self._walkFrom rootId));

            # Kind-targeted materialization: all nodes of a given kind.
            # Walks full tree but only includes matching kinds.
            # O(n) walk, result size = nodes of that kind.
            nodesOfKind = kind: self.allNodesWhere (node: node.kind == kind);

            # --- The plane interface ---

            # What an incremental plane reads this evaluation through. The plane's decision is
            # handed the FACADE, never `self`: the materialization surfaces, the node accessor and
            # the combinators are absent from the RECORD, so a read outside those three names cannot
            # be written against this value at all. The evaluator's prior is `self`, not the facade:
            # serving a clean attribute is the evaluator's read, through either demand form.
            #
            # ★ That closes the KEY SET, not reachability. `get id "children"` answers node records
            # carrying `decls` / `parent` and the co-located `_eval` cache, so a caller holding one
            # can evaluate through `_eval` without passing through `get`; and `get` takes any
            # string, so a dynamically constructed name is issuable whether or not the combinators
            # travel. Measured, and pinned by the facade cells. What survives that residual is the
            # property reuse rests on — the always-recompute branch below fires before the decision
            # is consulted, so no structural value is ever served from a prior evaluation.
            facade = interface.mkFacade {
              get = self.get;
              nodeIds = self.allNodeIds;
              resolutional = resolutionalAt;
            };

            # The reuse vocabulary, per node, and the subset of a decision's request that the
            # vocabulary admits. A name in that subset is served from the prior only where the
            # decision also calls the node clean; a dirty node recomputes whatever it lists. Both are
            # the same projection the facade carries, exposed so the intersection is inspectable
            # rather than only inferable from behaviour.
            resolutional = resolutionalAt;
            served = servedAt;

            # THE STRUCTURAL PARTITION OF THE ATTRIBUTE SET, PER NODE — the children /
            # derived-children / edges-* / includes attributes, materialized by the always-recompute
            # branch, readable WITHOUT forcing any resolutional attribute. Reads derive from it
            # statically. It is derived rather than declared: the substrate constructed these
            # attributes, so no impossibility argument is owed for them.
            #
            # It is an attribute-name-indexed RECORD and not a relation — `id -> {name -> value}`,
            # which is not even the arity of an edge set. Naming it for the attributes it partitions
            # is what keeps it distinct from the node-level dependency relation the seal publishes.
            # A child-bearing attribute is presented at depth one (`structural.flattenChildren`), the
            # shape the projection below reads; the others pass through unchanged.
            structuralAttributes =
              let
                structuralNamesAll = builtins.filter structural.projected (builtins.attrNames runAttributes);
              in
              id:
              prelude.genAttrs structuralNamesAll (
                name:
                structural.flattenChildren name (
                  if name == ntaChannel then ntaEnumerated childRecords.onDemand self id else self.get id name
                )
              );

            # THE SAME PARTITION AS A RELATION — `id -> [id]`, which is the arity the record above is
            # not. The projection itself is gen-graph's: it is edge vocabulary, it belongs beside the
            # library's other endpoint extractors, and keeping it there is what stops this evaluator
            # from growing a second copy of a contract the graph library already states.
            #
            # WHAT THIS SIDE SUPPLIES IS THE TWO FACTS ONLY THE SUBSTRATE HOLDS, and it supplies them
            # as VALUES rather than as an import in the other direction. `childBearing` is taken from
            # the same binding `evalAttr` branches on, so the predicate that decides which shape to
            # MATERIALIZE and the predicate that decides which shape to READ are one fact seen from
            # two sides rather than two literals that happen to agree.
            #
            # THE MEMBERSHIP AUTHORITY IS THE EVALUATED NODE SET, NOT THE REGISTRATION SET, and the
            # difference is the point: a structural relation must be allowed to name a node the walk
            # produced, so the larger set is the correct authority. `eval.nix`'s selection guard reads
            # the registration set for the opposite reason — it runs INSIDE a descent channel, where
            # consulting the set being produced is asking the question that is being answered. This
            # seat is not that one: it runs over a completed record, where `allNodeIds` and
            # `structuralAttributes` are sibling thunks.
            #
            # Reading this forces `allNodeIds`, hence the walk. That is the claim's meaning rather
            # than a leak — membership is a statement about the whole graph — and it is why the
            # surface exists on `eval` alone: `evalDebug` binds `allNodeIds` to a refusal, so there is
            # no authority for it to check against there.
            structuralEdges = graph.mkEndpointProjection structural.childBearing (
              t: builtins.elem t self.allNodeIds
            ) self.structuralAttributes;

            # The debug-mode validator for that relation, as a value, in the same seat and under the
            # same discipline as `decisionFindings` below: nothing in the production path forces it,
            # so it alters no production result. Forcing it reports every structural attribute of this
            # node whose value violates the codomain contract, and `[ ]` when none does — which is
            # what lets an assertion land on the returned message rather than on a caught throw.
            projectionFindings = graph.mkProjectionFindings structural.childBearing (
              t: builtins.elem t self.allNodeIds
            ) self.structuralAttributes;

            # The debug-mode validator, as a value. Nothing in the production path forces it, so it
            # alters no production result and is not a rule the plane must obey; forcing it reports
            # every attribute a decision named that this node's vocabulary does not contain.
            decisionFindings = interface.decisionFindings {
              inherit decision;
              resolutional = resolutionalAt;
              nodeIds = self.allNodeIds;
            };

            # PROVENANCE RIDES THE RESULT. Plain data the caller receives with its answer, never a
            # side channel and never debug-only: a print goes to stderr, which the evaluation cache
            # swallows after the first run, and a debug-only field is invisible in ordinary use.
            # A field that IS the result survives caching because it is what was cached.
            #
            # This library carries the field and never invents a record for it. The facts that get
            # stamped — an input past a benchmark-verified bound, and the bound itself — are the
            # engine's, derived from a cost curve measured there; the substrate holds no threshold
            # and makes no comparison. Carried, so no layer between the engine and the caller can
            # silently drop it.
            inherit provenance;
          }
        );
    in
    mkAccessor closedRound;

  # Diagnostic variant with shadow-stack cycle tracing.
  #
  # Uses attrset-based visited (O(1) cycle check) + parallel list for ordered
  # trace output. Cycles produce: "gen-scope: cycle: a.x -> b.x -> a.x"
  #
  # Trade-off: defeats Nix's native memoization — every get call creates a
  # new self with updated visited/traceList. Use eval for production.
  evalDebug =
    {
      scope,
      attributes,
      parseParent ? null,
    }:
    let
      checked = requireScope "evalDebug" scope;
      roots = checked.nodes;

      # The debug evaluator runs the same effective set for the same reason: a spawn the production
      # evaluator materializes and this one cannot see would make the trace a statement about a
      # different graph.
      runAttributes = effectiveAttributes "evalDebug" checked attributes;

      # The debug evaluator resolves on DEMAND only — it refuses materialization outright — so it
      # takes the demanding arm, which is the arm its inline copy carried.
      childRecordsStrict = childRecordsOf {
        attributes = runAttributes;
        requireChildrenAttribute = true;
        onDemand = ntaOnDemandOf (checked.kinds or null) checked.nodes;
      };
      mkSelf =
        visited: traceList:
        let
          # THE TRACE IS A RESULT, NOT A THROW FRAGMENT. `getTraced` answers with the read path
          # AND the value, and the path is readable WITHOUT forcing the value — so the trace is
          # available in exactly the case where it used to be reachable only by parsing a throw
          # message. It is the dynamic read recording, run against the same names the static
          # structural derivation is defined over, and it stays in the debug evaluator because
          # the fresh-self-per-get that records it is what defeats memoization.
          #
          # WHAT IT IS AND IS NOT: the path from the root read to this one. The union of reads
          # across sibling branches is not recoverable here — the thread runs downward into the
          # consumer's attribute functions, and their results are values, so nothing carries a
          # read set back up.
          # The application `getTraced` (an id the public accessor names) and `debugGetNta` (a
          # child's own id, read off the record `ntaMember` already resolved) share: cycle
          # detection against `visited`, the circular/record-shape refusals, and the `nta`
          # channel's `getNta` binding for a body that itself grows further `nta` children. `id`
          # is a LABEL here, carried into the trace and passed to `fn` — the record it names, if
          # any, is never re-read through it.
          applyTraced =
            id: at: attrName: traceEntry: path:
            if visited ? ${traceEntry} then
              throw "gen-scope: cycle detected: ${builtins.concatStringsSep " -> " path}"
            else
              let
                fn = runAttributes.${attrName};
                s = mkSelf (visited // { ${traceEntry} = true; }) path;
              in
              # The debug evaluator's production reading of a circular declaration is the
              # per-instance ascent: its fresh-self-per-get shadow stack already detects the
              # cross-instance re-entry a shared round exists to drive, and driving one here
              # would defeat the tracing the evaluator exists for.
              if isCircularDecl fn then
                debugCircular id fn s
              else if builtins.isAttrs fn then
                throw "gen-scope: attribute '${attrName}' on '${id}' is declared as a record that is not a circular declaration — an attribute is a function `self: id: value`, or the record `circular { carrier = { bottom; leq; height; quotient; }; } step` returns; anything else is refused by name rather than reaching Nix as an anonymous call error"
              else if runAttributes ? ${ntaChannel} then
                fn (
                  s
                  // {
                    getNta = debugGetNta s id;
                    ntaCursor = name: (import ./indexed.nix).byName (debugGetNta s id name);
                    getHostAt = debugGetHostAt s at;
                  }
                ) id
              else
                fn s id;

          # The read path and the memo cell's value; `getTraced` publishes it, `_childSet` keeps it.
          tracedCell =
            callerId: attrName:
            let
              id = identifier "self.getTraced" callerId;
            in
            builtins.seq id (
              let
                traceEntry = "${id}.${attrName}";
                path = traceList ++ [ traceEntry ];
                # `getHostAt`'s coordinates: the decode this by-id read already performs in `node`,
                # `null` for an id that is not an `nta` child's.
                at = ntaCoords (checked.kinds or null) checked.nodes runAttributes (mkSelf visited traceList) id;
              in
              {
                trace = path;
                value =
                  if !(runAttributes ? ${attrName}) then
                    throw (unknownAttribute id attrName)
                  else if attrName == spawnChannel && parseParent != null then
                    (import ./grown-node.nix).checked {
                      inherit parseParent;
                      nodes = roots;
                      channelOf = host: (mkSelf visited traceList)._childSet host spawnChannel;
                      inherit decodeNta;
                      ntaHolds =
                        t:
                        runAttributes ? ${ntaChannel}
                        &&
                          (import ./grown-node.nix).holds structural.ntaCandidatesMarker
                            ((mkSelf visited traceList)._childSet t.host ntaChannel)
                            t;
                    } id (applyTraced id at attrName traceEntry path)
                  else
                    applyTraced id at attrName traceEntry path;
              }
            );
          getTraced =
            callerId: attrName:
            let
              t = tracedCell callerId attrName;
            in
            builtins.seq t {
              inherit (t) trace;
              value = published attrName t.value;
            };
          # `getNta`, on this evaluator's reader. There is no co-located cache here to answer
          # from — a fresh accessor per read is what records the trace — so the attribute is
          # APPLIED directly on the record `ntaMember` already resolved, through `applyTraced`,
          # exactly as the production accessor's round-open arm applies it on `child.id`
          # (`getNtaAt`): the child is never re-read through the public `get`, so `getNta` mints
          # no identifier, decodes none, and never resolves the child through one — its own
          # door-named refusals fire (R6) rather than `get`'s reused, id-naming text, since
          # the caller invoked `getNta` and never minted or saw the child's identifier.
          debugGetNta =
            s: host: name: group: key: attrName:
            let
              product = s._childSet host ntaChannel;
              selected = if product ? ${name} then (import ./indexed.nix).at product.${name} group else null;
              child =
                if
                  selected != null
                  && (selected._type or null) == structural.ntaCandidatesMarker
                  && selected.incomplete != null
                then
                  throw "gen-scope.nta: a read of ${ntaChannel} reached group '${group}' of NTA '${name}', a candidate group whose children are not all representable: ${selected.incomplete}"
                else if product ? ${name} && builtins.isAttrs product.${name} then
                  ntaMember "`getNta`" (s.get host ntaChannel) host name group key
                else
                  ntaMember "`getNta`" product host name group key;
              traceEntry = "${identifier "getNta" child.id}.${attrName}";
              path = traceList ++ [ traceEntry ];
            in
            if !(runAttributes ? ${attrName}) then
              throw "gen-scope.nta: `getNta`: unknown attribute '${attrName}' on NTA '${name}' group '${group}' key '${key}' of host '${host}' (in self.get)"
            else if isQuotientAttr attrName then
              throw "gen-scope.nta: `getNta`: '${attrName}' on NTA '${name}' group '${group}' key '${key}' of host '${host}' demands a raw value of a quotient-converged instance — its carrier declares `quotient = true`, so what converged is a class representative under the declared order and not a fixed point of the step; `getNta` reads raw values only (in self.get)"
            else
              published attrName (
                applyTraced child.id {
                  inherit
                    host
                    name
                    group
                    key
                    ;
                } attrName traceEntry path
              );
          # `getHostAt`, on this evaluator's reader: the host's attribute at the coordinates the entry
          # path holds (`debugGetNta`'s, or the `ntaCoords` decode the by-id read already performs,
          # `null` for an id that is not an `nta` child's). Checked before `s.get`, as `debugGetNta`
          # checks its own; the same four texts as the production reader.
          debugGetHostAt =
            s: at: a:
            if at == null then
              hostAtUnbound a
            else if !(runAttributes ? ${a}) || isQuotientAttr a then
              hostAtMiss runAttributes isQuotientAttr at.host at.name at.group at.key a
            else
              (import ./indexed.nix).hostSel { v = s.get at.host a; } "v" at.name at.group at.key (
                hostAtMiss runAttributes isQuotientAttr at.host at.name at.group at.key a
              );
          debugCircular =
            id: decl: s:
            let
              declExtras = builtins.filter (
                n:
                !(builtins.elem n [
                  "carrier"
                  "kind"
                  "step"
                ])
              ) (builtins.attrNames decl);
              defect = carrierDefect (decl.carrier or null);
              go =
                n: prev:
                let
                  next = decl.step s id prev;
                  ascends = decl.carrier.leq prev next;
                in
                if ascends && decl.carrier.leq next prev then
                  next
                else if !ascends then
                  throw "gen-scope: circular attribute on '${id}' took a step its declared order does not ascend, at iteration ${toString n} — the step is not monotone on the declared carrier, so the iteration is not a Kleene ascent and no least fixed point is being computed"
                else if n >= decl.carrier.height then
                  throw "gen-scope: circular attribute on '${id}' is still ascending after ${toString (n + 1)} steps, so the declared height of ${toString decl.carrier.height} is exceeded — the bound is derived from the declaration, and what this refutes is the declaration rather than an iteration budget"
                else
                  go (n + 1) next;
            in
            if declExtras != [ ] then
              throw "gen-scope: circular attribute on '${id}' declares ${builtins.toJSON declExtras} beyond the declaration's three fields — `circular { carrier = ...; } step` returns exactly { kind, carrier, step }, and the field set is capped: a term beyond it is a return to the design sitting rather than a refinement"
            else if defect != null then
              throw "gen-scope: circular attribute on '${id}' ${defect}"
            else if decl.carrier.quotient then
              tagRepresentative (go 0 decl.carrier.bottom)
            else
              go 0 decl.carrier.bottom;
          # `isQuotientDecl` at a declared name, read in place (as in `eval`).
          isQuotientAttr =
            attrName:
            (runAttributes.${attrName}.kind or null) == "circular"
            && (runAttributes.${attrName}.carrier.quotient or null) == true;
        in
        {
          inherit getTraced;
          getNta = ntaUnbound;
          ntaCursor = cursorUnbound;
          getHostAt = hostAtUnbound;

          # The read path this accessor was reached along, as a value.
          trace = traceList;

          node =
            callerId:
            let
              id = identifier "self.node" callerId;
              nta = ntaTarget (checked.kinds or null) checked.nodes runAttributes (mkSelf visited traceList) id;
            in
            if roots ? ${id} then
              roots.${id}
            else if nta != null then
              ntaLookup id nta
            else if parseParent != null then
              let
                parentId = parseParent id;
                s = mkSelf visited traceList;
              in
              # The null parent is a control-flow guard, not a vocabulary one: it stops a null id
              # reaching `get`, where it would surface as a coercion failure rather than as the
              # unreachability this reports. The inline copy spelled it as an `else { }` on both
              # halves, which reached the same throw one attrset construction later.
              if parentId == null then
                throw "gen-scope: node '${id}' not reachable"
              else
                let
                  all = childRecordsStrict s parentId;
                in
                (all.raw or all).nodes.${id} or (throw "gen-scope: node '${id}' not reachable")
            else
              throw "gen-scope: evalDebug requires parseParent for non-root nodes";

          # The production accessor's two demand forms, with the same refusals.
          get =
            id: attrName:
            builtins.seq (identifier "self.get" id) (
              if isQuotientAttr attrName then
                throw (rawOnQuotient id attrName)
              else if attrName == ntaChannel then
                builtins.mapAttrs (
                  name:
                  (import ./indexed.nix).presentGroups (
                    group: g:
                    if (g._type or null) != structural.ntaCandidatesMarker then
                      g
                    else if g.incomplete != null then
                      throw "gen-scope.nta: a read of ${ntaChannel} reached group '${group}' of NTA '${name}', a candidate group whose children are not all representable: ${g.incomplete}"
                    else
                      g.members
                  )
                ) (getTraced id attrName).value
              else
                (getTraced id attrName).value
            );
          _childSet = id: attrName: builtins.seq (identifier "self.get" id) (tracedCell id attrName).value;
          getRepresentative =
            id: attrName:
            builtins.seq (identifier "self.getRepresentative" id) (
              if (runAttributes ? ${attrName}) && !(isQuotientAttr attrName) then
                throw (repOnNonQuotient id attrName)
              else
                (getTraced id attrName).value
            );

          # Internal: the composed child-record read, mirroring the production accessor's
          # `_childRecords` so the query surface answers against either evaluator. Its argument is
          # built the way `node` above builds one — from `mkSelf visited traceList`, never from a
          # captured outer accessor — so the reads it makes land in the trace rather than
          # bypassing the recording this evaluator exists for.
          _childRecords = id: (childRecordsStrict (mkSelf visited traceList) id).nodes;
          _childOrder = id: (childRecordsStrict (mkSelf visited traceList) id).nodeOrder;

          allNodes = throw "gen-scope: evalDebug does not support allNodes (use eval for materialization)";

          allNodeIds = throw "gen-scope: evalDebug does not support allNodeIds (use eval for materialization)";
        };
    in
    mkSelf { } [ ];

  # Reuse-driven evaluator. Same interface as `eval` with the plane's two arguments made
  # MANDATORY: an evaluation that means to reuse says which prior it reuses from and which
  # decision authorises it, rather than inheriting a default that decides for it. A thin
  # wrapper over `eval` — one code path, whose cold case is the same path under a decision
  # saying nothing is clean.
  #
  # THE PRIOR IS AN ACCESSOR, NOT A RESULT MAP. It is the prior evaluation record, which carries
  # both demand forms, `get` and, for a quotient carrier, `getRepresentative`. A plane facade
  # carries only `get`, and serving a quotient attribute from one is refused by name. The plane
  # is handed the prior evaluation to read, never a snapshot to hold: a projection is something
  # the EVALUATOR performs on demand from the accessor, not an artefact the plane constructs and
  # carries. The accessor is live inside the same evaluation — this reuse is INTRA-EVALUATION,
  # over the override cone and across targets composed within one evaluation. Nothing here
  # persists from one invocation of the evaluator to the next, and nothing here may claim to.
  # (Informed by Acar, Blelloch & Harper 2002, *Adaptive functional programming*: reusing clean
  # prior results is that paper's change propagation. The 2002 edition is the one this project
  # holds, and it does not use the later "self-adjusting computation" name.)
  evalWarm =
    {
      scope,
      attributes,
      parseParent ? null,
      prior,
      decision,
      provenance ? [ ],
      declaredDependencies ? null,
    }:
    eval {
      inherit
        scope
        attributes
        parseParent
        prior
        decision
        provenance
        ;
      # Checked under this entry's name, as `foldEquations` checks it under its own.
      declaredDependencies =
        if declaredDependencies == null then
          null
        else
          requireDeclaredDependencies "evalWarm" declaredDependencies;
    };

  # THERE IS NO DECLARED-READS PROJECTION HERE, and its absence is the design rather than a gap.
  # A read-set declared beside a rule does not simplify away — it never exists: the BODY IS THE
  # READ SET (Van Gelder 1991, Definition 3.3 and §8; Sagiv 1990, printed 664; Vogt, Swierstra &
  # Kuiper 1989, Definition 3.5 p. 139). A consumer wanting the read edges of a node reads them off
  # the graph's edge set, which is where they already are.
  #
  # WHAT THE PROJECTION USED TO SAY THAT IS STILL TRUE, kept because it is a property of the
  # evaluator and not of the retired surface: the dynamic read-set — the attributes a node actually
  # `self.get`s — is recoverable only via `evalDebug`'s fresh-self-per-get, which defeats the memo.
  # There is no pure, memo-preserving way to capture it, so the graph's edges are the inspectable
  # contract, and a validator over the dynamic recording is what shows whether they cover the reads
  # (Acar, Blelloch & Harper 2002: the read edges its change propagation walks. "Dynamic dependence
  # graph" is the later editions' name for that structure and does not appear in the edition this
  # project holds, so it is not used here.)
in
{
  inherit
    # The `nta` child identifier's total decoder, published so a caller can read an identifier back
    # into the coordinates it was minted from; the minting door is below.
    decodeNta
    # The seam guard's reason, published so a cell can assert the MESSAGE rather than the fact of a
    # refusal. `tryEval` catches the throw and discards its text, so the validator is the only
    # CI-testable form of a guard whose message names the reader, the target and the relation.
    ;
  # THE DOORS (R7): options first, one closed set, then the operands.
  #   eval      { decision?; declaredDependencies?; parseParent?; prior?; provenance?; } attributes scope
  #   evalDebug { parseParent?; } attributes scope
  # The scope is the subject — what is evaluated — and the attribute set is the grammar it is
  # evaluated under, so the grammar comes first and `eval opts attributes` is an evaluator waiting
  # for a scope.
  eval = door.options "eval" [
    "attributes"
    "scope"
  ] eval;
  evalDebug = door.options "evalDebug" [
    "attributes"
    "scope"
  ] evalDebug;
  # `evalWarm { parseParent?; provenance?; } { scope; attributes; prior; decision; }` — R7 (a): the
  # scope is the subject, and the grammar, the prior evaluation and the decision over it are three
  # configuration operands with no order among them that a caller could read off the call, so they
  # stay one open record, guarded against the options step (`optionsStep`).
  evalWarm = door.chained "evalWarm" evalWarm;
  # R7 (a)/(b): the reader and the target are two node identifiers of one sort, and the declared
  # relation beside them has no place in an order between them.
  # Built by hand, as `argumentBinding` is, because it publishes two optional fields: the record seam
  # gives neither, the read seam both.
  seamAcquisitionDefect =
    prelude.door
      {
        name = "gen-scope.seamAcquisitionDefect";
        required = [
          "declared"
          "reader"
          "target"
        ];
        optional = [
          "attrName"
          "through"
        ];
        open = true;
      }
      (
        r:
        seamAcquisitionDefect {
          inherit (r) reader target declared;
          attrName = r.attrName or null;
          through = r.through or "self.node";
        }
      );
  # `mkCandidates { members = { <key> = <seed>; }; incomplete = null | <reason>; }` — a CANDIDATE GROUP, which an
  # `nta` builder answers in place of a group's attribute set of seeds: the same seeds, closed, each under the
  # seed law, with a statement of whether they are all the group's children. A complete one reads as a closed
  # group. An incomplete one answers its members by key and refuses by name, with its reason, a read of any
  # other key and every enumeration that reaches it: listing only the members would silently omit children
  # the builder knows exist and cannot represent.
  mkCandidates =
    prelude.door
      {
        name = "gen-scope.mkCandidates";
        required = [ "members" ];
        optional = [ "incomplete" ];
      }
      (
        c:
        if !builtins.isAttrs c.members then
          throw "gen-scope.mkCandidates: `members' is an attribute set of seeds keyed by child key, not a ${builtins.typeOf c.members}"
        else if !((c.incomplete or null) == null || builtins.isString c.incomplete) then
          throw "gen-scope.mkCandidates: `incomplete' is null or a string stating why the members are not all the group's children, not a ${builtins.typeOf c.incomplete}"
        else
          {
            _type = structural.ntaCandidatesMarker;
            inherit (c) members;
            incomplete = c.incomplete or null;
          }
      );
  # The bound reader owns both the fast path and the declared-edge check.
  ntaCursor = reader: reader.ntaCursor;
  # `mintNtaId { host; name; group; key; }` — R7 (a): four strings with no order among them, named as
  # the record `decodeNta` answers, so `decodeNta (mintNtaId t) == t` holds of one record shape. The
  # evaluator mints through the positional core.
  mintNtaId = prelude.door {
    name = "gen-scope.mintNtaId";
    required = [
      "host"
      "name"
      "group"
      "key"
    ];
    open = true;
  } (t: mintNtaId t.host t.name t.group t.key);
  # The unchecked core the cold fold delegates to: a door on that path would re-check an argument
  # set the fold has just built.
  cores = {
    inherit
      eval
      spawnChannel
      kindField
      decodeNta
      ntaChannel
      ;
  };
}
