# The structural partition: ONE syntactic predicate over attribute NAMES.
#
# An attribute is STRUCTURAL when the graph's shape depends on it, and RESOLUTIONAL
# otherwise. The partition decides what may be reused from a prior evaluation: a structural
# value is always recomputed, so a dirty descendant stays reachable and a labelled
# reachability relation is never read stale.
#
# WHY A PREDICATE OVER THE NAME AND NOT AN ENUMERATION. `edges-<label>` is an OPEN FAMILY
# whose members are constructed during evaluation (`self.get id "edges-${label}"`, see
# `targetsAt` in calculus.nix, which every edge read resolves through), so no list of names
# can be complete. An under-inclusive partition admits a structural name into the reuse
# vocabulary, where a consumer naming it is served a STALE STRUCTURAL VALUE — a wrong answer
# reachable without malice, through nothing worse than a classifier that missed a label. A
# predicate over the name is TOTAL over any attribute set, including a caller's, which is the
# property an enumeration cannot have.
#
# WHY THE RESOLVER'S RELATION NAMES ARRIVE AS A BINDING AND NOT AS CLAUSES. The import relation is
# reached by the resolver under a NAME, and it has to be reserved here under the same one. Two
# literals agreeing is a coincidence, and the failure when they stop agreeing is silent: the
# traversed-but-unreserved name is served from a warm prior, so the evaluation completes over a
# STALE import relation and nothing in the result says so. `traversedRelations` is the one binding
# both modules read, and this predicate reserves its VALUES rather than restating a member — so a
# relation the resolver adds there is reserved without a second edit here. Reserving them one
# clause at a time would be the enumeration this file's first argument rejects, wearing a
# binding's name.
#
# WHY THE PREDICATE IS DERIVED AND NOT DECLARED. A declared classification (an author-supplied
# stratum) answers the same question, and the derived form governs: the burden of proof falls
# on the declaration, which must carry an argument that derivation is impossible. Derivation
# is available — this is it — so no such argument can be given.
#
# THE STATED DOMAIN, because a syntactic classifier has one. `structural` is decidable and
# total, but its FAITHFULNESS rests on consumers naming structural attributes inside the
# reserved namespace. A consumer that invents a structurally-meaningful attribute under a name
# outside the namespace is classified resolutional and may be reused. The substrate cannot
# detect semantic structurality — that is undecidable — so this residual is real and is NOT
# closed here. What catches it is the byte-parity oracle: a stale structural value is a parity
# failure. Three instruments, each with its own domain: the syntactic classifier for the
# decidable half, the reserved namespace for naming, the parity oracle for the residual.
#
# CONTAINMENT NEEDS NO TERM. The third boundary family — a node's parent — rides the node
# record's `.parent` field (`queries.nix`), so it never reaches the evaluator as an attribute
# name at all. An attribute-name predicate is total over the names that reach it, and
# containment is not one of them.
{ prelude }:
let
  # The resolver's traversal vocabulary, taken as a value from the one module that binds it.
  traversedRelations = import ./traversal-names.nix;
  traversedRelationNames = builtins.attrValues traversedRelations;

  # The reserved structural namespace. Every attribute named into it is structural, and
  # therefore always recomputed and never reused.
  edgePrefix = "edges-";

  # The node record's field carrying the labelled edge index `mkRoots` builds,
  # `{ <label> = [ target … ]; }`: raw, every declared label, targets in declared order, no mark
  # applied. It is a structural fact of the record, beside `parent`, and never an attribute name, so
  # it is not in the namespace above: `edges-<label>` is the consumer's VISIBLE traversal over it,
  # which the calculus filters by marks, while this field is what was authored. Every writer and
  # reader in this library takes the name from here.
  edgesField = "labelledEdges";

  structural =
    name:
    name == "children"
    || name == "derived-children"
    || name == "nta-children"
    || prelude.hasPrefix edgePrefix name
    # The relations the resolver traverses, read as a SET. This clause holds no relation name of
    # its own, which is what makes the classifier and the resolver one fact rather than two that
    # happen to agree.
    || builtins.elem name traversedRelationNames
    # A consumer-level name: `includes` is a boundary mark this library never reads, declared by
    # the layer above and reserved here on its behalf, so the partition is partly defined by the
    # caller's attribute set. Naming it in the substrate's own vocabulary is what puts a caller's
    # boundary mark inside a rule the substrate can apply.
    || name == "includes"
    # The boundary-mark floor the calculus reads at every edge source (ADR-0026: "a structural
    # attribute … never conditional at query time"), so a warm evaluation never serves a prior's.
    || name == markAttribute;

  # THE MARK ATTRIBUTE, bound once: `marks = self: id: [ { name; admits; } … ]`, read by
  # `resolve` (`calculus.nix`) at the source of every edge it considers. It is structural and is
  # NOT an edge relation: its codomain is a list of marks, not of node ids, so it is kept out of
  # the endpoint projection (`projected`), whose contract would refuse it. It is not in
  # `traversal-names.nix`, whose members are exactly the traversed relations and so are projected.
  markAttribute = "marks";

  # The structural names read as edge relations by `eval.nix`'s endpoint projection.
  projected = name: structural name && name != markAttribute;

  # The complement over a set of names. The reuse vocabulary is this projection and nothing
  # else, so a structural name contributes nothing to what may be served — not because a guard
  # rejected it, but because there is nothing for it to intersect with.
  resolutionalNames = names: builtins.filter (name: !(structural name)) names;

  # The attributes whose values are child-node records: the evaluator materializes their children
  # rather than returning the raw value. A materialization concern, not a partition concern — all
  # three are structural, and so is every other member of the partition.
  #
  # ★ ONE FACT, AND IT IS A DEPTH. `children` and `derived-children` carry records one level down
  # (id → record); `nta-children` carries them three levels down (NTA name → group → key → record),
  # because an `nta` group's key set is forced alone and a flat map would force every group at once.
  # The evaluator WRAPS at this depth and every one-level READ receives the flattened form, so the
  # predicate that decides what to materialize and the one that decides how to read are this one
  # binding seen from two sides.
  childDepth =
    name:
    if name == "children" || name == "derived-children" then
      1
    else if name == "nta-children" then
      3
    else
      0;

  childBearing = name: childDepth name > 0;

  # A child-bearing value at its depth, as the one-level map (child id → record) every read takes.
  # Below depth one the innermost keys are coordinates, not identifiers, so each record is re-keyed
  # by its own stamped `id` — a minted identifier, injective in the coordinates, so no two records
  # share a key. It forces every group's key set and each record to weak head normal form (its id),
  # never a record's fields beyond that: that is what an enumeration means.
  # A CANDIDATE GROUP (`mkCandidates`): an `nta` group answered as its members, with `incomplete`
  # null or the reason they are not all the group's children. Told by this marker, once per group.
  ntaCandidatesMarker = "gen-scope/nta-candidates";

  flattenChildren =
    name: value:
    let
      depth = childDepth name;
      go =
        d: v:
        if (import ./indexed.nix).is v then
          go d ((import ./indexed.nix).all v)
        else if d == 1 && (v._type or null) == ntaCandidatesMarker then
          (
            if v.incomplete != null then
              throw "gen-scope.nta: an enumeration of ${name} reached a candidate group whose children are not all representable: ${v.incomplete}"
            else
              go 1 v.members
          )
        else if d == 1 then
          builtins.listToAttrs (
            map (k: {
              name = v.${k}.id;
              value = v.${k};
            }) (builtins.attrNames v)
          )
        else
          builtins.foldl' (acc: k: acc // go (d - 1) v.${k}) { } (builtins.attrNames v);
    in
    if depth <= 1 then value else go depth value;
in
{
  inherit
    edgePrefix
    edgesField
    markAttribute
    projected
    structural
    resolutionalNames
    childDepth
    childBearing
    flattenChildren
    ntaCandidatesMarker
    ;
}
