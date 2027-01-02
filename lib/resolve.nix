# Resolution primitives and named attribute constructors.
#
# Neron (2015) and van Antwerpen (2018) resolution semantics.
# Kiama-inspired vocabulary (Sloane et al., 2010) for attribute definitions.
#
# Key design: import edges are COMPUTED ATTRIBUTES (the `imports` attribute), not structural
# fields. This allows dynamic import resolution.
#
# The relation NAME is not written down here. It comes from `lib/traversal-names.nix`, the one
# binding this module and the structural classifier both read: a relation this resolver traverses
# must be reserved as structural, or a warm evaluation may serve it from a prior graph and answer
# over a stale import relation without saying so. Two agreeing literals would make that a
# coincidence; one binding makes it a property.
#
# The EDGE NAMESPACE is not written down here at all. Every edge read in this module — the walks
# and the one-hop reads alike — is a resolution, and the calculus's `targetsAt` is the one place
# that constructs an `edges-<label>` name, from the prefix `structural` owns and publishes. A caller
# assembling the name itself still escapes, since a predicate over attribute names has no access to
# a caller's literals; that residual is named at `interface.nix`'s facade note.
{
  prelude,
  calculus,
  key,
}:
let
  door = import ./door.nix { inherit prelude; };
  nonSetDecls = import ./non-set-decls.nix;
  relations = import ./traversal-names.nix;
  # The calculus's one reader of a node's marks (`marks.nix`), so the "children" and "siblings"
  # gathers read an edge exactly as a resolution does. Its `structural` is imported in the call, not
  # bound here: only a gather pays for it.
  marks = import ./marks.nix {
    inherit key;
    structural = import ./structural.nix { inherit prelude; };
  };

  # A one-hop edge read is the resolution `wf = l` under mode "reachable": the
  # targets of the edges labelled `l` that leave `id`, each once, in the edge list's declared order.
  # Mode "reachable" because the read answers TARGET SCOPES, and a scope's reachable set is
  # "reachable" by definition — not because edges form a set: the store keeps parallel identical
  # edges (distinct paths under "witnesses"), and they are one scope here. So it reads the marks at `id` exactly as every resolution does (ADR-0026), keys a store-context
  # label or target by its text, and refuses a malformed edge list by name. The letter is a WFL term
  # (`wfl.lit`), never parsed, so no character of a label is read as path-expression syntax. A label
  # that is not a string is refused here naming the site, which `wellFormed`'s alphabet refusal
  # would not.
  oneHop =
    site: label: self: id:
    if builtins.isString label then
      map (a: a.node)
        (calculus.resolve {
          wf = calculus.wellFormed {
            alphabet = [ label ];
            expression = calculus.wfl.lit label;
          };
          dataFilter = _: true;
        } self id).answers
    else
      throw "gen-scope.${site}: the label is a ${builtins.typeOf label}, not a letter (a string)";

  # `"ancestors"`: every scope strictly above `id`, nearest first.
  ancestorsWf = calculus.wellFormed {
    alphabet = [ "parent" ];
    expression = "parent parent*";
  };

  # Shadow: merge two declaration sets, inner shadows outer (Neron §5 Def. 1).
  shadow = inner: outer: inner // prelude.filterAttrs (k: _: !(inner ? ${k})) outer;

  # Inherited attribute: the first non-null up the parent chain, as the one calculus reads it —
  # `parent*` under mode "visible", one rank (`$ < parent`, so the nearest declaration shadows every
  # farther one), one DECLARED competition group, and `single`. The declared `group` is what keeps a
  # shadowed ancestor's datum unforced: `default = throw "set X"` on an ancestor, overridden below,
  # answers the override. A parent chain that returns to itself is
  # refused by name at the calculus's `parent` read (D9), which is the refusal this
  # attribute always carried. Like every resolution it reads `marks` at each node it steps from.
  inheritWf = calculus.wellFormed {
    alphabet = [ "parent" ];
    expression = "parent*";
  };
  inheritOrder = calculus.labelOrder {
    alphabet = [ "parent" ];
    layers = [ [ "parent" ] ];
    endOfPath = -1;
  };
  inherit' =
    { resolve }:
    self: id:
    (calculus.resolve {
      wf = inheritWf;
      order = inheritOrder;
      mode = "visible";
      dataFilter = resolve;
      group = "inherited";
    } self id).single
      "inherited";

  # Inherited accumulator: the data along `parent*` from `id`, nearest first, one segment per scope.
  #
  # ★ THE CHAIN IS A RESOLUTION, NOT A HAND WALK. It is the calculus's `parent*`
  # under mode "reachable", whose answers come in first-reach order — nearest first on a chain — at
  # a cost linear in the chain on both the list and the update axis (`ci/bench/resolve-folds.sh`).
  # So it inherits the calculus's whole contract: a boundary mark at a scope withholds every edge it
  # does not admit (ADR-0026), a parent chain that returns to itself is refused by name (D9), and a
  # store-context id is keyed by its text. A withheld edge ends the chain SILENTLY: the reason is the
  # same resolution's `withheld`, read through `resolve`. Every scope on the chain answers, an empty
  # one with `[ ]`, because `extract`'s value is normalised to a list before the calculus sees it.
  #
  # ★ `combine ? null` STATES THE ORDERED-LIST DISCIPLINE AS A VALUE, and the reason is that Nix
  # compares no two functions: a default spelled `a: b: a ++ b` is indistinguishable at runtime from
  # a caller passing that same expression, so the concatenation could never be recognised and taken
  # in one pass. `null` is what makes it recognisable. The VALUE is unchanged for every caller that
  # supplied nothing — a right fold of `++` over the segments and `concatLists` of them are the same
  # list, order included — and a caller who DOES supply a `combine` gets the identical right fold
  # the recursion gave, now over a chain that cost linear to walk.
  inheritAll =
    {
      extract,
      combine ? null,
    }:
    self: id:
    let
      contribOf =
        node:
        let
          local = extract node;
        in
        if local != null then (if builtins.isList local then local else [ local ]) else [ ];
      segments =
        map (a: a.value)
          (calculus.resolve {
            wf = inheritWf;
            mode = "reachable";
            dataFilter = contribOf;
          } self id).answers;
      n = builtins.length segments;
    in
    if combine == null then
      builtins.concatLists segments
    else
      # The caller's `combine` folded RIGHT down the chain, which is the association the recursion
      # had: `combine local (combine parent (combine grandparent …))`. Nix publishes no right fold,
      # so it is `foldl'` over the indices in reverse with the accumulator on the right.
      builtins.foldl' (acc: i: combine (builtins.elemAt segments i) acc) (builtins.elemAt segments (
        n - 1
      )) (builtins.genList (i: n - 2 - i) (n - 1));

  # Inherited SET accumulator: the set-discipline sibling of `inheritAll`. A node's
  # value = its own contribution ∪ every ancestor's, walking UP the P-edge parent chain,
  # deduplicated. Where `inheritAll` is an ORDERED-LIST discipline (`combine = ++`,
  # keeps duplicates and depends on traversal order), `inheritSet` is a SET discipline:
  # an idempotent union, so a value contributed by several ancestors appears once and
  # the accumulated set stays bounded by the DISTINCT contributions along a deep chain
  # (a control-fact set — e.g. suppressed-policy names — tested by membership, where
  # order and multiplicity carry no meaning). This is the idempotent-`combine` case the
  # collection-attribute note distinguishes (Sloane 2010 §7; Van Wyk 2010 fold
  # operators): a semilattice merge whose result is order-independent, in contrast to
  # the ordered-list `++`. Nearest-first order is retained for a deterministic
  # rendering, but membership is the semantics.
  #
  # Delegates the parent walk (and thus the calculus's marks and D9) to `inheritAll`, then folds out
  # duplicates by `eq` (default structural `==`, matching the optional-`eq` idiom of
  # `circular`). Demand-driven: only the queried node's parent chain is
  # forced. Extract contract is `inheritAll`'s: `node -> [value] | value | null`.
  #
  # A typed inherited-attribute channel for a control fact: a consumer rides a
  # first-class `suppressedPolicies :: [Name]` attribute (self ∪ ancestors) rather than
  # smuggling the set as a reserved decls key through the generic context inheritance.
  inheritSet =
    {
      extract,
      eq ? (a: b: a == b),
    }@args:
    self: id:
    let
      all = inheritAll { inherit extract; } self id;
      len = builtins.length all;
      # One index list, shared by every element's look-back. A per-element prefix would be the
      # Theta(n^2) allocation this replaces, so the prefix is expressed as the `j < i` guard below.
      idx = prelude.genList (i: i) len;
    in
    # First-occurrence dedup, INDEX-BASED, the shape `mkRoots`' `nodeOrder` ships: one pass
    # emitting each element no earlier element is equivalent to. The fold form it replaces re-copied
    # the kept list at every element (`acc ++ [ x ]`) and allocated Theta(n^2) to emit Theta(n);
    # this one allocates its output and one index list. `ci/bench/resolve-inherit-set.sh` holds it
    # to 1.05 per doubling and holds the prior fold, kept there as an arm, to exceeding the same
    # budget in the same run.
    #
    # ★ OMITTED DEFAULT `eq` (`!(args ? eq)`) FOLLOWS ADR-0034'S STRINGS-ONLY KEPT-VALUE RULE (as
    # `combines.setUnion` does): strings equal by text absorb every later twin's store-path string
    # context onto the first occurrence via `prelude.absorb`, grouped by context-free text
    # (`prelude.groupBy`) while preserving nearest-first order. Non-strings keep index-based `==`
    # dedup with no arbitrary deep walk (the stated non-string boundary), and an explicitly passed
    # `eq` (`args ? eq`, including invalid values such as `null`) runs the caller's predicate
    # verbatim with no context attached across custom-equality strings.
    #
    # ★ SCANNING EVERY EARLIER ELEMENT AND SCANNING ONLY THE KEPT ONES SELECT THE SAME FIRSTS,
    # BECAUSE `eq` IS AN EQUIVALENCE. This is the set discipline stated above — an idempotent,
    # order-independent semilattice merge (Van Wyk 2010) — so equivalence is what `eq` already has
    # to be for the result to mean anything, and under transitivity a dropped element's class is
    # represented by the kept element it was dropped for. A caller passing a NON-transitive relation
    # would see this and the fold disagree, and would already have had no set.
    if args ? eq then
      prelude.concatMap (
        i:
        let
          x = builtins.elemAt all i;
        in
        prelude.optional (!(builtins.any (j: j < i && eq (builtins.elemAt all j) x) idx)) x
      ) idx
    else if len < 2 then
      all
    else
      let
        tagged = map (i: {
          inherit i;
          v = builtins.elemAt all i;
        }) idx;
        parts = prelude.partition (t: builtins.isString t.v) tagged;
        absorbSite = {
          fn = "gen-scope.inheritSet";
          subject = "an inherited set";
          at = "";
        };
        byText = prelude.groupBy (t: builtins.unsafeDiscardStringContext t.v) parts.right;
        keptStrings = map (
          g:
          let
            first = prelude.head g;
            twins = map (t: t.v) (prelude.tail g);
          in
          {
            inherit (first) i;
            v = prelude.absorb absorbSite first.v twins;
          }
        ) (prelude.attrValues byText);
        others = parts.wrong;
        oIdx = prelude.genList (i: i) (builtins.length others);
        keptOthers = prelude.concatMap (
          k:
          let
            t = builtins.elemAt others k;
          in
          prelude.optional (!(builtins.any (j: j < k && (builtins.elemAt others j).v == t.v) oIdx)) t
        ) oIdx;
        kept =
          if parts.right == [ ] then
            keptOthers
          else if others == [ ] then
            prelude.sort (a: b: a.i < b.i) keptStrings
          else
            prelude.sort (a: b: a.i < b.i) (keptStrings ++ keptOthers);
      in
      map (t: t.v) kept;

  # ── THE CIRCULAR ATTRIBUTE — A KIND-TAGGED DECLARATION, EVALUATED AT THE EVALUATOR ──
  #
  # THEORY. A circular attribute's value is the least fixed point of its equation, and that is
  # well defined only under conditions on the value domain: "Circular attributes are well-defined
  # as the least fixed-point solution to their equations, IF their semantic functions are monotonic
  # and yield values over a lattice of bounded height" (Söderberg & Hedin 2013 §2.4, printed 305),
  # restated at §4.1, printed 311, with the third term explicit — "a lattice of bounded height, that
  # the semantic function is monotonic, and that a BOTTOM VALUE is provided as the starting point of
  # the fixed-point iteration". Those terms are what `carrier` declares — plus a fourth, `quotient`,
  # which states whether `leq` orders a QUOTIENT of the value space rather than the raw values
  # (key-set inclusion, a projection's order). A quotient carrier is admissible per instance — what
  # converges is the CLASS, and the price a coarsening pays is stating its height — but it cannot
  # be a simultaneous member of a shared round, whose convergence needs antisymmetry; the term is
  # REQUIRED and TOTAL because an absent declaration would decide that soundness question silently.
  #
  # NONE OF THE TERMS IS DERIVABLE FROM `f`. The step arrives as an opaque caller-supplied function
  # over an open vocabulary, so nothing here can recover an order the caller did not state.
  # Declaring them is the only honest option.
  #
  # THIS COMBINATOR NO LONGER EVALUATES. It returns the DECLARATION — a kind-tagged record carrying
  # the kind, the carrier's terms and the step — and the evaluator reads it at demand time: JastAdd
  # declares a circular attribute WITH its lattice data at the declaration, and CIRCULAR-ATTR-EVAL
  # reads it there (Söderberg & Hedin 2013 §2.4, Figure 5). Sealed inside an applied closure, the
  # carrier was unreadable: the demand path could not decide admission at re-entry, could not
  # compute the composed iteration bound, and could not tell a circular attribute from an ordinary
  # one. The declaration's field set is exactly { kind, carrier, step } and the carrier's is exactly
  # { bottom, leq, height, quotient } — both capped: a term beyond the declared set is refused by
  # the evaluator rather than admitted as a refinement.
  #
  # VALIDATION MOVED WITH THE EVALUATION: an incomplete carrier is refused BY NAME at the
  # declaration's FIRST DEMAND (`lib/eval.nix`), `tryEval`-catchably — not here, where a throw at
  # declaration time would arrive before any evaluation a caller could catch, and not by Nix's
  # arity machinery, whose refusals carry no name of ours. The iteration itself — the per-instance
  # ascent, the shared round over an instance SCC, the derived bound `Σ hᵢ + 1` — lives with the
  # evaluator, which is the only surface that can see the instances a demand actually walks.
  circular =
    {
      carrier ? null,
    }:
    f: {
      kind = "circular";
      inherit carrier;
      step = f;
    };

  # Collection attribute combinator (Sloane 2010 §7).
  # Traversal uses COMPUTED attributes, not structural fields; the child direction reads the
  # accessor's composed child-record read (`self._childRecords`), so a traversal gathers over
  # spawned children exactly as the query surface enumerates them.
  #
  # ★ `combine ? null` STATES THE ORDERED-LIST DISCIPLINE AS A VALUE, for the reason given at
  # `inheritAll`: Nix compares no two functions, so a default spelled `a: b: a ++ b` is
  # indistinguishable from a caller passing that expression and the concatenation can never be
  # recognised. The default arm folded `++` over the per-target segments and re-copied the
  # accumulated list once per TARGET — a node's children, imports, ancestors or labelled edge set,
  # so the quantity grows with the graph rather than with anything an author writes down. A caller
  # supplying a `combine` still gets the left fold, unchanged and at the caller's own cost.
  # `gathers self host child` — whether a gather at `host` takes `child` from its child list: the
  # child's own marks on its `parent` edge. A listed child whose `.parent` is another node, or none,
  # has no such edge to `host`, and is REFUSED by name rather than dropped: the list and the field
  # state two different containments, and a silent drop would hide the mistake (a choice, as at a
  # spawned child in the same state; the listings still report it). The reverse, a node whose
  # `.parent` is `host` but which `host` does not list, is not gathered, silently: finding it would
  # mean reading every node, and an inbound `parent` resolution does return it.
  gathers =
    self: host: child:
    let
      p = (self.node child).parent or null;
    in
    if p != host then
      throw "gen-scope.collectionAttr: node '${host}' lists '${child}' among its children, but the parent of '${child}' is ${
        if p == null then "null" else "'${p}'"
      }; a gather reads the marks of the edge from the child to its parent, and there is none to '${host}'. Select by `.parent`, or gather a raw list by passing a function as `traverse`"
    else
      marks.admitsEdge self child "parent";

  collectionAttr =
    {
      traverse,
      extract,
      combine ? null,
      filter ? _: true,
    }:
    self: id:
    let
      targets =
        if builtins.isFunction traverse then
          traverse self id
        else if traverse == relations.imports then
          oneHop "collectionAttr" relations.imports self id
        # A child is gathered over its containment edge, child → parent, letter `parent`, which the
        # CHILD authors, so the child's marks decide it (ADR-0026) whichever way it is read; the
        # host's marks govern only its own way up, and are read here only so that an undeclared
        # `marks` is refused at every node, as `resolve` refuses it. Not a resolution: one per child
        # would walk the chain above it for cycles and read ancestors a declared body never named.
        else if traverse == "children" then
          builtins.seq (marks.nodeMarks self id) (builtins.filter (gathers self id) (self._childOrder id))
        # A sibling is read up the asker's own edge and down the sibling's: the asker's marks decide
        # the first, each sibling's the second.
        else if traverse == "siblings" then
          let
            p = (self.node id).parent;
          in
          builtins.seq (marks.nodeMarks self id) (
            if p == null || !(marks.admitsEdge self id "parent") then
              [ ]
            else
              builtins.filter (cid: cid != id && gathers self p cid) (self._childOrder p)
          )
        # The two multi-step traversals are resolutions, so each reads the marks, D9
        # and the text-keyed id exactly as `resolve` does; a withheld edge drops its scopes silently.
        else if traverse == "ancestors" then
          map (a: a.node)
            (calculus.resolve {
              wf = ancestorsWf;
              dataFilter = _: true;
            } self id).answers
        else if traverse == "neron" then
          # Every scope `neron.wf` reaches, once, at its `<p`-least path: the visibility order
          # `$ < imports < parent` IS the published self → imports → parent contract, and the sort is
          # stable, so imports keep their declaration order. The operator-less `genericClosure` keeps
          # each id's first occurrence in list order, compared by text — `reachable`'s own dedup.
          map (it: it.key) (
            builtins.genericClosure {
              startSet = map (w: { key = w.node; }) (
                builtins.sort (x: y: calculus.neron.order.pathPrecedes x.path y.path)
                  (calculus.resolve {
                    inherit (calculus.neron) wf;
                    mode = "witnesses";
                    dataFilter = _: true;
                  } self id).answers
              );
              operator = _: [ ];
            }
          )
        else if prelude.hasPrefix "label:" traverse then
          oneHop "collectionAttr" (prelude.removePrefix "label:" traverse) self id
        else
          throw "gen-scope: collectionAttr: unknown traverse '${traverse}'";
      filtered = builtins.filter (tid: filter (self.node tid)) targets;
      perTarget = map (
        tid:
        let
          r = extract self tid;
        in
        if r == null then
          [ ]
        else if builtins.isList r then
          r
        else
          [ r ]
      ) filtered;
    in
    if combine == null then builtins.concatLists perTarget else builtins.foldl' combine [ ] perTarget;

  # Import-scoped collection: demand-driven (Neron §2.4, rule I).
  collectImports =
    extract: self: id:
    prelude.concatMap (importId: extract self importId) (
      oneHop "collectImports" relations.imports self id
    );

  # Global collection (WARNING: forces full tree — Tier 2). Answers in MATERIALIZATION
  # order (`self.allNodeIds`), not the codepoint key order `attrNames self.allNodes` would
  # give — the same undeclared-order defect the reverse walk had (see the ORDER comment at
  # `calculus.nix`'s converse): an attrset is a set, so enumerating it and discarding the walk that built it
  # loses a declared order to an incidental one. `allNodeIds` is the walk kept.
  collect =
    {
      filter ? _: true,
    }:
    extract: self:
    prelude.concatMap (
      id:
      let
        node = self.node id;
      in
      if filter node then extract self id else [ ]
    ) self.allNodeIds;

  # Kinded collection: filter nodes by their `kind` field.
  collectByKind =
    kind: extract: self:
    collect { filter = n: n.kind == kind; } extract self;

  # Follow a custom edge label from a node.
  followEdge =
    label: self: id:
    oneHop "followEdge" label self id;

  # Collect data from nodes reachable via a custom edge label.
  collectByLabel =
    label: extract: self: id:
    prelude.concatMap (targetId: extract self targetId) (followEdge label self id);

  # Record subtyping (van Antwerpen 2018 §2.3, Fig. 4, <:-Rec): `sub` is a subtype of `super` when
  # every field visible in `super` resolves in `sub` to a field whose type is a subtype. `wf` and
  # `order` say which edges carry fields and which declaration wins; both records are read through
  # them. Whether one TYPE is a subtype of another is the object language's judgement, so the caller
  # states it: `typeSubtype` answers a boolean, or the list of record pairs it reduces to, a
  # contravariant position naming its pair the other way round. The records compared are the pairs
  # reached from the first, each once, so a record that refers to itself is compared under the
  # assumption that it holds (the greatest relation). That is an extension: the paper states no rule
  # for recursive records.
  subtypeOf =
    o: self:
    let
      # A scope's declarations, interpreted: an absent `decls` field answers `{ }`, as the spawn handle
      # and the fold's `nodeData` serve it, and a `decls` that is not an attribute set is refused by
      # name (`non-set-decls.nix`), for the scope it was reached at and only when its fields are read.
      fieldsOf =
        id: n:
        let
          d = n.decls or { };
        in
        if builtins.isAttrs d then (o.fields or (x: x)) d else throw (nonSetDecls "subtypeOf" id d);
      # One record of a comparison. The field set of each scope it reaches is built once, not once per
      # field, so the cost stays linear in the record's width, and only where a field is looked for.
      record =
        id:
        let
          fieldSets = builtins.listToAttrs (
            map
              (
                a:
                let
                  k = key.identifier "subtypeOf" a.node;
                in
                {
                  name = k;
                  value = fieldsOf k a.value;
                }
              )
              (calculus.resolve {
                inherit (o) wf;
                dataFilter = n: n;
              } self id).answers
          );
        in
        {
          names = builtins.attrNames (builtins.zipAttrsWith (_: _: null) (builtins.attrValues fieldSets));
          # The one visible declaration, or null; two that tie are refused by `single`, naming both.
          field =
            x:
            (calculus.resolve {
              inherit (o) wf order;
              mode = "visible";
              group = x;
              dataFilter =
                n:
                let
                  fields = fieldSets.${key.identifier "subtypeOf" n.id};
                in
                if fields ? ${x} then { type = fields.${x}; } else null;
            } self id).single
              x;
        };
      obligations =
        { sub, super }:
        x:
        let
          wanted = super.field x;
          offered = sub.field x;
          verdict = o.typeSubtype {
            field = x;
            sub = offered.type;
            super = wanted.type;
          };
        in
        if builtins.seq wanted offered == null then
          false
        else if verdict == true then
          [ ]
        else if verdict == false || builtins.isList verdict then
          verdict
        else
          throw "gen-scope.subtypeOf: `typeSubtype` answered a ${builtins.typeOf verdict} for field '${x}'; it answers a boolean, or the list of `{ sub; super; }` record pairs that must hold";
      compare = recordPair (
        { sub, super, ... }:
        let
          wanted = record super;
          answers = map (obligations {
            sub = record sub;
            super = wanted;
          }) wanted.names;
          holds = !(builtins.elem false answers);
        in
        {
          key = builtins.toJSON [
            (key.identifier "subtypeOf" sub)
            (key.identifier "subtypeOf" super)
          ];
          holds = builtins.seq (self.node sub) holds;
          next = if holds then builtins.concatLists answers else [ ];
        }
      );
    in
    recordPair (
      pair:
      builtins.all (i: i.holds) (
        builtins.genericClosure {
          startSet = [ (compare pair) ];
          operator = i: map compare i.next;
        }
      )
    );
  recordPair = prelude.door {
    name = "gen-scope.subtypeOf";
    required = [
      "sub"
      "super"
    ];
  };
in
{
  inherit
    collectImports
    collectByKind
    followEdge
    collectByLabel
    ;
  # THE DOORS (R7): options first, one closed set checked when `f opts` is formed,
  # then the operands, then the protocol tail (`self id`), which stays positional and last (OQ5).
  inherit' = door.options "inherit'" [ "resolve" ] inherit';
  inheritAll = door.options "inheritAll" [ "extract" ] inheritAll;
  inheritSet = door.options "inheritSet" [ "extract" ] inheritSet;
  circular = door.options "circular" [ ] circular;
  # `traverse` before `extract`: the targets are chosen, then read — the order `collectByLabel label
  # extract` and `collectImports extract` already keep.
  collectionAttr = door.options "collectionAttr" [
    "traverse"
    "extract"
  ] collectionAttr;
  collect = door.options "collect" [ ] collect;
  # `subtypeOf { wf; order; typeSubtype; fields ?; } self { sub; super; }`: the two records are of one
  # sort and their order is the whole meaning, so each is named (R7 (b)).
  subtypeOf = prelude.door {
    name = "gen-scope.subtypeOf";
    required = [
      "wf"
      "order"
      "typeSubtype"
    ];
    optional = [ "fields" ];
  } subtypeOf;
  # `shadow { inner; outer; }` (R7 (b)): two declaration sets of one sort, and which shadows which is
  # the whole meaning, so each is named (Neron §5 Def. 1's own terms) rather than remembered by
  # position. The positional core stays the library's own.
  shadow = prelude.door {
    name = "gen-scope.shadow";
    required = [
      "inner"
      "outer"
    ];
    open = true;
  } (r: shadow r.inner r.outer);
}
