# RESOLUTION OF A GROWN NODE, and the refusal of one id spawned by two hosts.
#
# A spawned key is the node's id in the whole scope. Two hosts spawning one key name two nodes by one
# id, and a read by that id can answer only one of them, so it is refused where a read can see it.
# Imported where a grown node is read, so an evaluation that grows nothing binds none of it.
rec {
  # The hosts are named in bytewise order, so every read that meets the clash says the same thing.
  refuse =
    childId: a: b:
    if b < a then
      refuse childId b a
    else
      throw "gen-scope: hosts '${a}' and '${b}' each spawn a child '${childId}'. A spawned key is the child's id in the whole scope, so this is one id naming two nodes, and a read by id could answer only one of them. Write the key as `\"${childId}@\${id}\"` in the builder and pass the exported `parseParent` to the evaluation. If one shared node was meant, register it in the scope and select it through `children`.";

  # Whether a host's `nta` product holds a child at the coordinates, refusing nothing. A candidate
  # group (`marker`) keeps its children one level down.
  holds =
    marker: product: t:
    let
      group = (import ./indexed.nix).at product.${t.name} t.group;
      members = if (group._type or null) == marker then group.members else group;
    in
    product ? ${t.name} && group != null && members ? ${t.key};

  # A host's children are refused where `parseParent` gives an id to another host that spawned it too:
  # a read of that id answers the other record. `raw` is unchecked, for the lookup and the walk.
  checked =
    {
      parseParent,
      nodes,
      # The channel of a host the parent chain reaches.
      channelOf,
      # An `nta` identifier's coordinates, or null, and whether its host's product holds a child there.
      decodeNta,
      ntaHolds,
    }:
    let
      spawned =
        host: childId:
        let
          channel = channelOf host;
        in
        (channel.raw or channel).nodes ? ${childId};
      # Tested, never looked up: a parent that is not there is the lookup's refusal.
      present =
        seen: id:
        nodes ? ${id}
        ||
          !(builtins.elem id seen)
          && (
            let
              at = decodeNta id;
              up = parseParent id;
            in
            if at != null then
              present ([ id ] ++ seen) at.host && ntaHolds at
            else
              up != null && present ([ id ] ++ seen) up && spawned up id
          );
      clashes = parent: childId: parent != null && present [ childId ] parent && spawned parent childId;
    in
    host: raw:
    let
      sole = builtins.all (
        childId:
        parseParent childId == host
        || !(clashes (parseParent childId) childId)
        || refuse childId host (parseParent childId)
      ) raw.nodeOrder;
    in
    {
      nodes =
        assert sole;
        raw.nodes;
      nodeOrder =
        assert sole;
        raw.nodeOrder;
      inherit raw;
    };

  resolve =
    {
      self,
      nodes,
      parseParent,
      # The registry's spawn function, or null where no registry runs one.
      spawn,
      childrenAt,
      genericResolve,
      # `self.node` without the question of a second host, for the reads that hold the host and compare.
      resolveNode,
      channelOf,
      decodeNta,
      ntaHolds,
    }:
    let
      # ── THE PARENT CHAIN, GROUNDED BEFORE IT IS DESCENDED ──
      # `parseParent` names an id; nothing obliges that id to resolve. Handed straight to
      # `childRecords.strict`, an unresolvable one falls through to `genericResolve`, whose
      # walk re-enters `resolveNode` through the very child being looked up and diverges
      # into `stack overflow; max-call-depth exceeded` — an abort `tryEval` cannot catch,
      # naming neither the node nor the parent. The SIBLING failure on the same user error —
      # a parent that resolves but does not carry the child — has always been a clean named
      # throw, so one arm of one error class was diagnostic and the other was divergent.
      # This grounds the chain first: walk `parseParent` up to a root, and refuse by name
      # when it runs out or turns back on itself. Cost is O(depth) over ids, forcing no
      # record, against the child-record read it guards.
      parentGrounds =
        seen: pid:
        if nodes ? ${pid} then
          true
        else if builtins.elem pid seen then
          false
        else
          let
            up = parseParent pid;
          in
          if up == null then false else parentGrounds ([ pid ] ++ seen) up;

      # The spawn channels over records in hand, never `self`, so a lookup made while a channel is
      # computed cannot re-enter them. No `nta` channel: its builders read attributes.
      trees = builtins.mapAttrs tree nodes;
      tree =
        host: n:
        let
          channel = spawn {
            record = _: n;
            node = id: if id == host then n else seek id;
          } host;
        in
        {
          inherit (channel) nodes;
          below = builtins.mapAttrs tree channel.nodes;
        };
      # A builder's read of another node, answered along the same trees, lazily.
      seek =
        id:
        let
          find =
            acc: t:
            if acc != null then
              acc
            else
              t.nodes.${id} or (builtins.foldl' find null (builtins.attrValues t.below));
          found = builtins.foldl' find null (builtins.attrValues trees);
        in
        if nodes ? ${id} || decodeNta id != null then
          self.node id
        else if found != null then
          found
        else
          genericResolve id;
      hostsOf =
        let
          below =
            host: t:
            builtins.concatMap (id: [ { inherit id host; } ] ++ below id t.below.${id}) (
              builtins.attrNames t.nodes
            );
        in
        builtins.groupBy (e: e.id) (
          builtins.concatMap (host: below host trees.${host}) (builtins.attrNames trees)
        );
      # The node `parseParent` places under `parentId`.
      under =
        id: parentId:
        if !(parentGrounds [ id ] parentId) then
          throw "gen-scope: node '${id}' not reachable (parent: ${parentId}) — '${parentId}' does not resolve either: its `parseParent` chain reaches no root. A parent naming a node the scope cannot ground is the same user error as a parent that does not carry the child, and it is refused the same way."
        else
          let
            all = childrenAt parentId;
          in
          (all.raw or all).nodes.${id}
            or (throw "gen-scope: node '${id}' not reachable (parent: ${parentId})");
    in
    {
      inherit under;
      record = resolveNode;
      # A lookup no `parseParent` answers takes the first host its walk meets, so it asks for a second.
      found =
        id:
        let
          node = genericResolve id;
          hosts = hostsOf.${id} or [ ];
        in
        if spawn != null && builtins.seq node (builtins.length hosts > 1) then
          refuse id (builtins.head hosts).host (builtins.elemAt hosts 1).host
        else
          node;
      # What a grown host's spawn builders run on.
      reader = {
        inherit (self) node;
        record = resolveNode;
      };
      checked = checked {
        inherit
          parseParent
          nodes
          channelOf
          decodeNta
          ntaHolds
          ;
      };
    };
}
