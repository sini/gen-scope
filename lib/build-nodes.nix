# Scope graph construction: produces the node set AND the declared vertex order.
#
# Output shape: { nodes = { id = { id, kind, parent, decls, labelledEdges }; }; nodeOrder = [ id … ]; }
# No pre-indexed edges — relationships are computed via attributes.
# Edge declarations are published on each node record as `labelledEdges` (`{ <label> = [ target … ]; }`), for
# consumers to use in attribute definitions; `decls` is returned exactly as the caller wrote it.
#
# ── WHY A RECORD AND NOT A BARE NODE MAP ──
# The algebraic graph layer carries vertices as a LIST (`lib/graph.nix`, where `overlay` and
# `connect` concatenate), and an attrset is a SET: collapsing that list through `listToAttrs` and
# back out through `attrNames` computes a declared order and then discards it, leaving bytewise
# codepoint order as the residue. The order is not absent from the substrate; it is destroyed by
# THAT COLLAPSE, which is the shape this constructor does not have. `nodeOrder` is that order,
# kept. It is a list of strings — plain data, so it crosses a library boundary as a value rather
# than as a re-handed build.
#
# The order cannot live INSIDE the node attrset: a reserved top-level key would be enumerated as a
# node by every consumer that reads `attrNames`, and a Nix attrset has no other channel.
#
# `edgeGraphs` is an ORDERED LIST of `{ label, graph }` rather than a label-keyed attrset, because
# an attrset has no order to carry: enumerating a label space with `attrNames` makes the order in
# which edge graphs contribute a function of alphabetical label spelling. A list has somewhere for
# the caller's declared order to live. It is the caller's OWN label space, open on every label
# except `P` and `I`, which are this constructor's names for the containment and import relations,
# and `imports` and `parent`, the calculus's letters for them, and `_` and `$`, which the calculus
# reads as syntax and never as a letter; all six are refused by name at the entry — see the
# reservation below.
#
# `kindSetDefect` is `cascade.nix`'s registry type check, taken as a formal for `require-scope.nix`'s
# reason: the test belongs with the fold and the refusal belongs at the door. This constructor owns
# the door the malformed record would otherwise be BUILT at.
{
  prelude,
  kindSetDefect,
  key,
}:
let
  door = import ./door.nix { inherit prelude; };
  graph = import ./graph.nix;
  nonSetDecls = import ./non-set-decls.nix;
  # The record field the edge index rides, named once (`structural.nix`).
  inherit (import ./structural.nix { inherit prelude; }) edgesField;

  # ── THE RESERVED LABELS, REFUSED BY NAME ──
  # `P` and `I` are this constructor's OWN names for containment and import. Neither is an ordinary
  # label — the partial-function guard is stated of `P` by name (Neron 2015 §2.2), and the label
  # index is built from every label except it — so a caller's graph arriving under one of these
  # names is read as a relation this library privileges rather than as the labelled edges the
  # caller declared. The reservation is a refusal AT THE ENTRY rather than a convention a caller is
  # trusted to know, and it is unconditional: a reservation that lapsed when `parentGraph` happened
  # to be empty would leave the caller's graph silently PROMOTED to the privileged relation instead
  # of silently displacing it, which is the same defect entered from the other side.
  reservedLabels = [
    {
      label = "P";
      relation = "the containment relation, whose edges arrive as the `parentGraph` argument";
    }
    {
      label = "I";
      relation = "the import relation, whose edges arrive as the `importGraph` argument";
    }
    # The calculus's two reserved LETTERS (`calculus.nix`): `imports` reads the import relation and
    # `parent` the node's `.parent`, never an `edges-` attribute, so a lifted label spelled like
    # either would be held in the record's `labelledEdges` and walked by nothing.
    {
      label = "imports";
      relation = "the calculus's import letter, whose edges arrive as the `importGraph` argument";
    }
    {
      label = "parent";
      relation = "the calculus's containment letter, whose edges arrive as the `parentGraph` argument";
    }
    # The calculus's two NON-LETTERS (`calculus.nix` `lettersLaw`): no alphabet may list either, so
    # a label spelled like one would be carried and walked by no resolution at all (P14's reach
    # census, `ci/tests/reach-census.nix`).
    {
      label = "_";
      relation = "the path-expression grammar's any-label wildcard, which no alphabet may list as a letter";
    }
    {
      label = "$";
      relation = "the extended label marking the end of a path, which no alphabet may list as a letter";
    }
  ];

  nonEmpty = g: g.nodes != [ ] || g.edges != [ ];

  # ── NODE KINDS REGISTER ──
  # A node's `kind` used to be `kindById.${id} or null` and nothing else: a per-id, free-form string
  # with no registry behind it and no validation in front of it. Any spelling was a kind, an id
  # absent from `kindById` was a node of no kind at all, and a node minted during evaluation carried whatever its
  # producer wrote — so the kind set grew as freely as the node set, and neither growth was
  # observable from anywhere. A well-founded order over kinds cannot live on a set like that: an
  # order needs a domain, and this one had none.
  #
  # So a caller that declares kinds declares them AGAINST A REGISTRY, and an unregistered name is
  # refused BY NAME. The formal is sentinel-guarded rather than required, and the rule underneath it
  # is total in both directions: declaring a `kind` with no registry is refused just as an
  # unregistered spelling is. It is the absent-declaration case that the free-form version got
  # wrong, and defaulting it to "anything goes" is the same defect wearing a default.
  #
  # A caller declaring NO kinds is unaffected and pays nothing — there is no kind to be unregistered,
  # and the kind order over an empty vocabulary is trivially well founded. What such a caller cannot
  # do is spawn, because an expansion descends a rank and a node with no kind has none.
  unregisteredKinds =
    kinds: kindById:
    let
      declared = prelude.filter (t: t != null) (builtins.attrValues kindById);
      registered = builtins.attrNames (kinds.kinds or { });
    in
    prelude.unique (prelude.filter (t: !(builtins.elem t registered)) declared);

  mkRoots =
    {
      parentGraph ? graph.empty,
      importGraph ? graph.empty,
      edgeGraphs ? [ ],
      decls ? { },
      kindById ? { },
      kinds ? null,
      strict ? true,
      containedAs ? { },
    }:
    let
      # A node id is a string that MAY carry store-path context, and an attribute name cannot: Nix
      # aborts uncatchably on `{ ${ctxId} = …; }`. Every id-keyed table below is keyed by the id's
      # context-free TEXT (`toKey`), while `node.id`, `parent` and the edge targets keep the id as
      # the caller wrote it, so the answer carries its context.
      toKey = key.attrKey "mkRoots";

      reservedOffenders = prelude.filter (
        r: prelude.any (c: c.label == r.label) edgeGraphs
      ) reservedLabels;

      declaredKinds = prelude.filter (t: t != null) (builtins.attrValues kindById);
      unregistered = if kinds == null then [ ] else unregisteredKinds kinds kindById;

      # A label names a DIMENSION, not a node, so two contributions claiming one label is a genuine
      # collision with no order semantics to resolve it. The list form makes that expressible where
      # the attrset could not, so the list form owes the refusal: unguarded, the second contributor's
      # vertices survive into the node set while its edges are silently emptied, leaving nodes whose
      # declared relations are blank and undetectable from outside.
      duplicateLabels =
        let
          byLabel = builtins.groupBy (c: c.label) edgeGraphs;
        in
        prelude.filter (l: builtins.length byLabel.${l} > 1) (builtins.attrNames byLabel);

      # ── THE REGISTRY IS ADMITTED BEFORE IT IS READ ──
      # This arm DOMINATES the two below it, and the order is load-bearing rather than stylistic:
      # `unregisteredKinds` reads `kinds.kinds or { }`, and that read IS the unvalidated read. Nix's
      # sibling bindings have no order, so the only thing that sequences the admission ahead of the
      # use is putting it first in this chain.
      #
      # It is the same accept-list, the same two-armed detail and the same admit-set as
      # `require-scope.nix`'s fifth conjunct — one property, one answer, two doors — under this
      # entry's own name. What it buys here is that the malformed scope record is never CONSTRUCTED,
      # so the residual door at `requireScope` covers only the route that skips this one: a
      # hand-built record, which this library's own suite uses and the published surface permits.
      #
      # ★ `null` PASSES AND SO DOES AN ABSENT `kinds`. The formal's own default is `null`, and
      # `gen-link` calls `mkRoots { importGraph; decls; }` with no registry at all — reading this
      # arm as "require a registry" breaks every kindless caller, which is most of them.
      registryDefect = if kinds == null then null else kindSetDefect kinds;

      contributions =
        if registryDefect != null then
          throw "gen-scope.mkRoots: `scope.kinds` must be a kind registry, whose `kinds` maps each name to the kind `mkKinds` minted under it; ${registryDefect}. Mint the kinds with `mkKinds` over their declarations and pass the result."
        else if kinds == null && declaredKinds != [ ] then
          throw "gen-scope.mkRoots: `kindById` declares kind(s) ${builtins.toJSON (prelude.unique declaredKinds)} but no `kinds` registry was supplied. A kind is a name in a registered vocabulary, not a free string: without the registry there is no order for the kinds to be ranked in, so nothing can say that an expansion descends and every spelling is its own kind. Register them with `mkKinds` and pass the result as `kinds`, or declare no kinds."
        else if unregistered != [ ] then
          throw "gen-scope.mkRoots: `kindById` declares kind(s) ${builtins.toJSON unregistered} that the supplied `kinds` registry does not carry. An unregistered kind has no rank, so nothing can decide whether an expansion into or out of it descends — register the kind, or use one that is registered."
        else if reservedOffenders != [ ] then
          throw "gen-scope.mkRoots: `edgeGraphs` carries reserved label(s) ${
            builtins.toJSON (map (r: r.label) reservedOffenders)
          }: ${
            prelude.concatMapStringsSep "; " (r: "'${r.label}' is ${r.relation}") reservedOffenders
          }. A reserved label is this library's own name for a relation it privileges, and `edgeGraphs` does not extend to it — supply those edges as the argument named, or relabel them."
        else if duplicateLabels != [ ] then
          throw "gen-scope.mkRoots: `edgeGraphs` claims label(s) ${builtins.toJSON duplicateLabels} more than once. A label names a dimension, not a node, so two contributions under one label is a collision with no order semantics to resolve it — merge them with `overlay` before contributing, or give each its own label."
        else
          # `P` and `I` become contributions IFF their graph is non-empty. Including them
          # unconditionally would emit `labelledEdges.I = [ ]` on every node of every import-free
          # graph — a node-value divergence under an identical id set.
          prelude.optional (nonEmpty parentGraph) {
            label = "P";
            graph = parentGraph;
          }
          ++ prelude.optional (nonEmpty importGraph) {
            label = "I";
            graph = importGraph;
          }
          ++ edgeGraphs;

      # ── THE DECLARED SEQUENCE ──
      # Segments, each ordered by something written down. `parentGraph` and `importGraph` lead
      # because they are the two relations this constructor privileges by name, and their position
      # is THIS SIGNATURE's declaration, fixed for every caller rather than an enumeration artefact.
      # `decls` and `kindById` are attrset formals, so a vertex known only from their keys has no
      # declared position anywhere: it takes the codepoint TAIL, which is stated rather than left to
      # be whatever `attrNames` happened to return. No sort is introduced — the tail is already in
      # `attrNames` order and the leading segments preserve.
      declaredSequence =
        prelude.concatMap (c: c.graph.nodes) contributions
        # The formal's own test sits in this operand, where the constructor first forces `decls`:
        # a key-set read of the record (`? nodes`, `attrNames`) forces no part of it.
        ++ (
          if builtins.isAttrs decls then
            builtins.attrNames decls
          else
            throw (nonSetDecls "mkRoots" null decls)
        )
        ++ builtins.attrNames kindById;

      # First-occurrence dedup, INDEX-BASED: one `listToAttrs` recording first positions, one pass
      # reading them back. A fold carrying a `seen` attrset copies that attrset per element and is
      # quadratic on both the list and the set axes, while being CHEAPER on lookups — so a
      # lookup-only budget certifies the quadratic form and rejects this one.
      nodeOrder =
        let
          n = builtins.length declaredSequence;
          # Each id's key is formed once, here, and read back by position below.
          keys = map toKey declaredSequence;
          firstAt = prelude.listToAttrs (
            prelude.genList (i: {
              name = builtins.elemAt keys i;
              value = i;
            }) n
          );
        in
        prelude.concatMap (
          i:
          let
            v = builtins.elemAt declaredSequence i;
          in
          prelude.optional (firstAt.${builtins.elemAt keys i} == i) v
        ) (prelude.genList (i: i) n);

      # The `P` contribution's edges, found by label in the list. There is no label-keyed attrset to
      # subtract from, so `I` reaches the record's `labelledEdges` by the same path as an ordinary label.
      parentEdges =
        let
          ps = prelude.filter (c: c.label == "P") contributions;
        in
        if ps == [ ] then [ ] else (builtins.head ps).graph.edges;

      # Pre-index P edges by source (child → parent), then validate the partial-function constraint.
      # strict=true: deepSeq forces all validations upfront (errors surface immediately).
      # strict=false: validation is lazy (errors surface only when a conflicting node's parent is read).
      parentIndex =
        let
          grouped = builtins.groupBy (e: toKey e.from) parentEdges;
          validated = prelude.mapAttrs (
            from: edges:
            if builtins.length edges > 1 then
              throw "gen-scope: node '${from}' has ${toString (builtins.length edges)} parent edges (P must be a partial function, Neron §2.2). If this node should exist under multiple parents, use distinct IDs (e.g., '${from}@parent1', '${from}@parent2')."
            else
              (builtins.head edges).to
          ) grouped;
        in
        if strict then builtins.deepSeq validated validated else validated;

      # Every contribution except `P`, in contribution order. Duplicate labels are refused above, so
      # this `listToAttrs` cannot collide.
      edgeIndex = prelude.listToAttrs (
        map (c: {
          name = c.label;
          value = builtins.mapAttrs (_: es: map (e: e.to) es) (
            builtins.groupBy (e: toKey e.from) c.graph.edges
          );
        }) (prelude.filter (c: c.label != "P") contributions)
      );

      # ── TWO CHANNELS, NOT ONE NAMESPACE ──
      # A node's `decls` is the caller's declaration, returned exactly as written; the edge index
      # `mkRoots` builds from the declared edge graphs is a structural fact of the node and rides its
      # own published field `labelledEdges` (`structural.edgesField`), beside `parent` (the
      # containment relation's). Injecting the index into `decls` under a reserved key made the two
      # share a namespace, and a right-biased `//` replaced a caller's own key of that name without a
      # word.
      #
      # A `decls` entry that is not an attribute set is refused by name when that node's `decls` is
      # read, and only then: the test is inline in each constructor's read, so an undemanded node's
      # malformed entry never fires, and the message is `non-set-decls.nix`'s, the one text every
      # reader of a node's `decls` refuses with.

      # A node carries its kind's VALUE (`kindValue`) only in a scope where some
      # registered kind declares one, and that is decided ONCE per scope, by choosing the node
      # constructor here rather than testing per node: a scope with no kinds, or kinds carrying no
      # value, keeps the record it always had and pays nothing per node. It takes the id as written,
      # which the record keeps, and that id's key, which every table above is indexed by.
      hasValue =
        kinds != null && (prelude.any (kd: kd.kindValue != null) (prelude.attrValues kinds.kinds));
      # P is stored as parent. Only an index with no other labels can be shared:
      # a declared label with no outgoing edges here must still map to [].
      # Keep the empty record outside the constructor and write the root label
      # in place, so labelled roots need neither a map thunk nor a second record.
      # Key-only emptiness check: `edgeIndex == { }` probes `edgeIndex.type`, forcing an unread `type`-labelled edge graph.
      emptyLabels = hasValue && builtins.attrNames edgeIndex == [ ];
      emptyIndex = { };
      nodeOf =
        if !hasValue then
          id: k: {
            inherit id;
            # Checked above against the registry, so this is a lookup rather than an admission.
            kind = kindById.${k} or null;
            parent = parentIndex.${k} or null;
            decls =
              if builtins.isAttrs (decls.${k} or { }) then
                decls.${k} or { }
              else
                throw (nonSetDecls "mkRoots" k decls.${k});
            # Store edge declarations for consumers to build computed attributes from
            ${edgesField} = prelude.mapAttrs (_label: idx: idx.${k} or [ ]) edgeIndex;
          }
        else if emptyLabels then
          id: k: {
            inherit id;
            ${if containedAs ? ${k} then "_containedAs" else null} = containedAs.${k};
            kind = kindById.${k} or null;
            kindValue =
              if (kindById.${k} or null) == null then null else kinds.kinds.${kindById.${k}}.kindValue;
            parent = parentIndex.${k} or null;
            decls =
              if builtins.isAttrs (decls.${k} or { }) then
                decls.${k} or { }
              else
                throw (nonSetDecls "mkRoots" k decls.${k});
            ${edgesField} = emptyIndex;
          }
        else
          id: k: {
            inherit id;
            kind = kindById.${k} or null;
            kindValue =
              if (kindById.${k} or null) == null then null else kinds.kinds.${kindById.${k}}.kindValue;
            parent = parentIndex.${k} or null;
            decls =
              if builtins.isAttrs (decls.${k} or { }) then
                decls.${k} or { }
              else
                throw (nonSetDecls "mkRoots" k decls.${k});
            ${edgesField} = prelude.mapAttrs (_label: idx: idx.${k} or [ ]) edgeIndex;
          };

    in
    # ── THE ROOT LABEL ── `containedAs` maps a root's id to the label of the registry containing it,
    # the label of the root's incoming containment edge, as a spawn entry's key is its children's and
    # an NTA's name its children's. The roots it names carry it under the internal field `_containedAs`, as a spawned child carries its entry's, read
    # only by the query `containedAs`, which answers null beside them; a caller declaring none builds
    # every record as before, and the scope never carries the map.
    assert
      { } == containedAs
      || (
        if !builtins.isAttrs containedAs then
          throw "gen-scope.mkRoots: `containedAs` must be an attribute set mapping a root's id to its label, not a ${builtins.typeOf containedAs}."
        else
          let
            names = builtins.attrNames containedAs;
            vertices = builtins.listToAttrs (
              map (id: {
                name = toKey id;
                value = null;
              }) nodeOrder
            );
            malformed = prelude.filter (k: !builtins.isString containedAs.${k}) names;
            unknown = prelude.filter (k: !(vertices ? ${k})) names;
          in
          if malformed != [ ] then
            throw "gen-scope.mkRoots: `containedAs` gives ${builtins.toJSON malformed} a label that is not a string. A root's label is the name of the registry containing it."
          else if unknown != [ ] then
            throw "gen-scope.mkRoots: `containedAs` labels ${builtins.toJSON unknown}, which name no vertex of this scope. A label is answered for the root it names, so it labels a vertex the contributions, `decls` or `kindById` declare."
          else
            true
      );
    builtins.seq parentIndex (
      {
        inherit nodeOrder;
        nodes = builtins.listToAttrs (
          map (
            id:
            let
              k = toKey id;
            in
            {
              name = k;
              value =
                if emptyLabels then
                  nodeOf id k
                else if containedAs ? ${k} then
                  nodeOf id k // { _containedAs = containedAs.${k}; }
                else
                  nodeOf id k;
            }
          ) nodeOrder
        );
      }
      # The registry travels WITH the node set, because the evaluator needs the same vocabulary
      # this constructor validated against and a second formal there would be a second declaration.
      # `null` is the no-kinds case and reads as one: an evaluator handed it runs no spawn channel,
      # which is exactly right for a scope whose nodes have no kinds to descend from.
      # `carry-kinds.nix` is the one literal whose definition site `requireScope` recognises.
      // import ./carry-kinds.nix kinds
    );

  # ── MULTI-PARENT ATTACHMENT, THE OTHER HALF OF THE `P`-PARTIAL-FUNCTION REFUSAL ──
  # `parentIndex`'s own throw above recommends minting a distinct `@`-suffixed id per parent when one
  # root is conceptually attached under N>1 parents, but ships neither direction of that convention.
  # These two pure functions ship it, as an opt-in the CALLER applies before building `parentGraph` —
  # `mkRoots` itself is untouched, because a pre-multiplied id already resolves correctly today
  # (each minted id carries exactly one `P` edge, so the partial-function constraint is never
  # violated in the first place). Co-located here because the recommending error string lives here;
  # each reaches the top-level surface through its name in `lib/default.nix`'s `inherit
  # (modules.mkRoots)` clause, which the suite holds equal to this module's exports.
  #
  # Neither function calls `hashIdentity` or reaches `mint.nix`: an `@`-suffixed id is an
  # IDENTIFIER (ADR-0016 ruling 5's "taken by declaration"), never routed through the one minting
  # authority for IDENTITY.
  mintAttachmentId =
    bareId: parents: parent:
    if !(builtins.isString bareId) then
      throw "gen-scope: mintAttachmentId: bareId must be a string, got ${builtins.typeOf bareId}"
    else if !(builtins.isList parents) then
      throw "gen-scope: mintAttachmentId: parents must be a list, got ${builtins.typeOf parents}"
    else if !(builtins.isString parent) then
      throw "gen-scope: mintAttachmentId: parent must be a string, got ${builtins.typeOf parent}"
    else if builtins.match ".*@.*" bareId != null then
      throw "gen-scope: mintAttachmentId: bareId '${bareId}' contains '@', reserved to separate a multiply-attached id from its parent (Neron §2.2, mkRoots' own throw). Choose a bareId with no '@'."
    else if builtins.length parents <= 1 then
      bareId
    else if !(builtins.elem parent parents) then
      throw "gen-scope: mintAttachmentId: parent '${parent}' is not a member of the parents passed for '${bareId}'."
    else
      "${bareId}@${parent}";

  # The inverse: recovers the parent half of a `mintAttachmentId`-minted id, or `null` on a bare
  # (unattached, or single-parent) id. First-`@`-split, so a parent id that itself contains `@`
  # (chained/nested attachment) round-trips correctly — everything after the FIRST `@` is the
  # parent, whatever it contains.
  parseParent =
    id:
    if !(builtins.isString id) then
      throw "gen-scope: parseParent: id must be a string, got ${builtins.typeOf id}"
    else
      let
        m = builtins.match "[^@]*@(.*)" id;
      in
      if m == null then null else builtins.head m;
in
{
  inherit
    mintAttachmentId
    parseParent
    ;
  # Every field defaulted: one closed options set and nothing after it.
  mkRoots = door.options "mkRoots" [ ] mkRoots;
}
