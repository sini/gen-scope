# Structural queries as thin wrappers over self.node and self._childRecords (on an armed body's
# reader, over self.node and self._childOrder).
#
# parent is structural (on the node). children, descendants, siblings and the
# descendant tests read the child direction through the accessor's composed
# child-record read (`self._childRecords`), which is `children` with the spawn
# channel's half — a spawned node is a node (one graph, one node notion), so a
# query surface reading the declared half alone answers about a different node
# set than the evaluator materializes.
{
  prelude,
  key,
  decodeNta,
  ntaChannel,
}:
let
  # A node id may carry store-path string context, which an attribute name cannot: the visited sets
  # below are keyed by the id's text, and the answers keep the id as written.
  toKey = key.attrKey "queries";

  # Every query reaches `self.node` or `self.get`, which refuse a non-string id by name. The three
  # below also hold a name they only COMPARE, and a comparison answers `false` about a record rather
  # than refusing it, so each refuses that argument itself, ahead of the walk.
  string = import ./string-argument.nix;

  parent = self: id: (self.node id).parent;

  # An armed body's reader carries the marker `reader` (an unarmed one never does) and no
  # `_childRecords` (a named refusal): a body reads a node's children through the guarded names, `_childOrder` and `node`,
  # so each child is a declared read. The unarmed reader answers through `_childRecords`,
  # unchanged. The test is spelled at each use rather than bound, so the library binds nothing for it.

  children =
    self: id:
    if self ? reader then
      builtins.listToAttrs (
        map (cid: {
          name = toKey cid;
          value = self.node cid;
        }) (self._childOrder id)
      )
    else
      self._childRecords id;

  childrenIds = self: id: self._childOrder id;

  # The label of `id`'s incoming containment edge, or null. NO PUBLISHED RECORD FIELD CARRIES IT: each channel's
  # label is read where its producer records it, and the channel is decided by MEMBERSHIP, the decision `node` itself
  # makes (ADR-0035), never by an identifier's spelling. An identifier `decodeNta` recognizes is first offered to its
  # decoded host's `nta` product AS BUILT, the read `node`'s own `nta` arm makes (`ntaTarget`): a member under its
  # name, group and key is an `nta` child, and its label is that name, the key the product files it under. A
  # candidate group is tested on its `members`, as `ntaMember` tests it, so a member `node` serves from an incomplete
  # group answers its name rather than the group's refusal; the marker is spelled in place, as `_containedAs` is,
  # and the candidate cells of `ci/tests/contained-as.nix` hold the spelling. The host is resolved once, as `node`
  # resolves it, so the read is flat in nesting depth. The product read goes through `tryEval` because an
  # evaluation whose kinds declare no NTA runs no such channel and refuses the name there. Every other id, a
  # non-member included, is answered by `node`, which refuses a non-member exactly as it refuses it anywhere: a
  # registered root or a spawned child is a record its producer built one by one, and its label is the one that
  # producer stamped under the internal field `_containedAs` (`build-nodes.nix`, `eval.nix`), or null for a root no
  # label names. The evaluation is the only argument, so every label is the evaluation's own.
  containedAs =
    self: id:
    let
      t = decodeNta id;
      p = builtins.tryEval (self._childSet t.host ntaChannel);
      fam = (if p.success then p.value else { }).${t.name} or { };
      g =
        if (import ./indexed.nix).is fam then
          (
            let
              g = (import ./indexed.nix).at fam t.group;
            in
            if g == null then { } else g
          )
        else
          fam.${t.group} or { };
    in
    if
      t != null
      && p.success
      && (if (g._type or null) == "gen-scope/nta-candidates" then g.members ? ${t.key} else g ? ${t.key})
    then
      t.name
    else
      (self.node id)._containedAs or null;

  ancestors =
    self: id:
    let
      go =
        visited: nid:
        let
          p = (self.node nid).parent;
        in
        if p == null then
          [ ]
        else if visited ? ${toKey p} then
          [ ]
        else
          [ p ] ++ go (visited // { ${toKey p} = true; }) p;
    in
    go { ${toKey id} = true; } id;

  siblings =
    self: id:
    let
      p = (self.node id).parent;
    in
    if p == null then [ ] else builtins.filter (cid: cid != id) (self._childOrder p);

  descendants =
    self: id:
    let
      go =
        visited: nid:
        let
          cids = self._childOrder nid;
        in
        prelude.concatMap (
          cid: if visited ? ${cid} then [ ] else [ cid ] ++ go (visited // { ${cid} = true; }) cid
        ) cids;
    in
    go { ${toKey id} = true; } id;

  # Early-return walk: O(depth) best case instead of always building full list.
  isAncestor =
    self: ancestorId: id:
    builtins.seq (string "isAncestor" "a node identifier" ancestorId) (
      let
        go =
          visited: nid:
          let
            p = (self.node nid).parent;
          in
          if p == null then
            false
          else if p == ancestorId then
            true
          else if visited ? ${toKey p} then
            false
          else
            go (visited // { ${toKey p} = true; }) p;
      in
      go { ${toKey id} = true; } id
    );

  # DFS with early termination: avoids building full descendant list.
  isDescendant =
    self: descendantId: id:
    builtins.seq (string "isDescendant" "a node identifier" descendantId) (
      let
        go =
          visited: nid:
          let
            cids = self._childOrder nid;
          in
          builtins.any (
            cid:
            if visited ? ${cid} then
              false
            else if cid == descendantId then
              true
            else
              go (visited // { ${cid} = true; }) cid
          ) cids;
      in
      go { ${toKey id} = true; } id
    );

  # Delegates to eval's nodesOfKind (selective walk) instead of forcing allNodes.
  # Armed (`self ? reader`), the walk is the enumeration `allNodeIds` read through `node`, so every node it ranges
  # over is a declared read; unarmed, `nodesOfKind`'s selective walk, unchanged.
  nodesByKind =
    self: kind:
    if self ? reader then
      let
        t = string "nodesByKind" "a kind name" kind;
      in
      builtins.listToAttrs (
        prelude.concatMap (
          nid:
          let
            n = self.node nid;
          in
          prelude.optional (n.kind == t) {
            name = toKey nid;
            value = n;
          }
        ) self.allNodeIds
      )
    else
      self.nodesOfKind (string "nodesByKind" "a kind name" kind);
in
{
  inherit
    parent
    children
    childrenIds
    containedAs
    ancestors
    siblings
    descendants
    isAncestor
    isDescendant
    nodesByKind
    ;
}
