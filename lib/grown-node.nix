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

  # Ground a `parseParent` chain before descending it: walk up to a root (crossing `nta` host hops
  # when `decodeNta` is supplied) with an attrset `seen` table so cycles and unresolvable chains
  # refuse in O(depth) without forcing any record.
  parentGrounds =
    {
      nodes,
      parseParent,
      decodeNta ? (_: null),
    }:
    let
      go =
        seen: pid:
        if nodes ? ${pid} then
          true
        else if seen ? ${pid} then
          false
        else
          let
            t = decodeNta pid;
          in
          if t != null then
            go (seen // { ${pid} = true; }) t.host
          else
            let
              up = parseParent pid;
            in
            if up == null then false else go (seen // { ${pid} = true; }) up;
    in
    go;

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

  # The entries of a walk, which took each spawned node no `parseParent` places from the host it
  # stood under: one id under two hosts is refused. A host reached twice repeats its child, no clash.
  soleHosts =
    es:
    let
      taken = builtins.filter (e: e ? spawnedBy) es;
      byId = builtins.listToAttrs taken;
      repeated = builtins.length (builtins.attrNames byId) != builtins.length taken;
      hostsOf = builtins.mapAttrs (_: map (e: e.spawnedBy)) (builtins.groupBy (e: e.name) taken);
      sole = builtins.all (
        e:
        let
          a = builtins.head hostsOf.${e.name};
          b = e.spawnedBy;
        in
        a.from == b.from
        || (
          if a.id != b.id then
            refuse e.name a.id b.id
          else
            throw "gen-scope: distinct paths ${builtins.toJSON a.from} and ${builtins.toJSON b.from} both spawn '${e.name}'. Place their parents with parseParent."
        )
      ) taken;
    in
    assert !repeated || sole;
    es;

  # ── WHICH HOST CLAIMS WHICH ID ──
  # The names every host's spawn builders return, with the host and the entry they came from. No
  # child's record is read: its kind is its entry's `produced`, so a broken record, or a result
  # gen-scope refuses, hides no name. A builder that fails before it returns its names leaves its
  # entry in `unknown`: nothing says whether that host claims an id. Nix cannot catch an abort, a
  # missing attribute or a type error; those stop the read with the host named in the error's context.
  # A host an `nta` channel grew is not asked, since its host's attributes would have to run.
  claims =
    {
      self,
      nodes,
      kinds,
      identifier,
      validated,
      spawnedAt,
      minted,
      parseParent,
      isCircularDecl,
      namesHandle,
      trialReader,
    }:
    let
      # Each entry points at its counterpart along the same containment path.
      run =
        otherTrees: serve:
        let
          trees = builtins.mapAttrs root nodes;
          # An addressed seed can read a host attribute whose body asks for a spawned node.
          trial = trialReader (id: read "grown record" id);
          read =
            host: id:
            let
              parent = if parseParent == null then null else parseParent id;
              edge = placed [ id ] parent id;
            in
            if parent == null then
              serve host id
            else if edge == null then
              missing host id
            else
              edge.record id;
          # A root begins a path. Each step retains its parent path, spawn label and child key.
          root = host: n: start (otherTrees.${host} or (check.root host n)) host n;
          start =
            peers: host: n:
            let
              kind = if (n.kind or null) == null then null else kinds.${n.kind} or null;
            in
            if kind == null || kind.spawns == { } then
              { }
            else
              branch peers [ host ] true host n (if nodes ? ${host} then n else self.node host) kind;
          # Follow the parser inside this trial. A placed record may itself read an unplaced child.
          placed =
            seen: parent: key:
            let
              home =
                if nodes ? ${parent} then
                  trees.${parent}
                else if minted parent then
                  root parent (trial.node parent)
                else if builtins.elem parent seen then
                  { }
                else
                  let
                    up = parseParent parent;
                    edge = if up == null then null else placed ([ parent ] ++ seen) up parent;
                  in
                  if edge == null then { } else edge.below.${parent} or { };
            in
            select home key;
          select =
            home: key:
            let
              hits = builtins.filter (e: e.claimed ? ${key}) (builtins.attrValues home);
            in
            if hits == [ ] then
              # A failed builder has not shown that the key is absent. Preserve its own error.
              if home == { } then
                null
              else
                builtins.seq (builtins.head (builtins.attrValues home)).checkedNames null
            else
              # Validate all sibling labels before following a placement into their children.
              builtins.seq (builtins.head hits).checkedNames (builtins.head hits);
          branch =
            peers: route: grounded: host: own: actual: kind:
            let
              reader.node =
                callerId:
                let
                  id = identifier "self.node" callerId;
                in
                if id == host then
                  own
                else if nodes ? ${id} then
                  self.node id
                else if minted id then
                  trial.node id
                else
                  read host id;
              # The actual record is reached through this same parent edge, without looking up the parent again.
              children = spawnedAt host actual;
              # Reuse these builders' results under the same checks as a normal record acquisition.
              valid = validated host own (label: entriesHere.${label}.raw);
              entriesHere = builtins.mapAttrs (
                label: spawn:
                let
                  raw = builtins.addErrorContext "while asking host '${host}' which ids its spawn '${label}' claims" (
                    if isCircularDecl spawn.builder then
                      throw "a circular builder claims no ids"
                    else
                      spawn.builder (namesHandle host reader) host
                  );
                  shape = builtins.tryEval (
                    if builtins.isAttrs raw then
                      "set"
                    else if builtins.isList raw then
                      "list"
                    else
                      throw "neither"
                  );
                  named = map (
                    e:
                    builtins.tryEval (
                      if builtins.isAttrs e && builtins.isString (e.name or null) then
                        {
                          name = builtins.seq e.name (builtins.unsafeDiscardStringContext e.name);
                          inherit (e) value;
                        }
                      else
                        throw "no name"
                    )
                  ) raw;
                  records =
                    if shape.value == "set" then
                      raw
                    else if shape.success then
                      builtins.listToAttrs (map (e: e.value) (builtins.filter (e: e.success) named))
                    else
                      { };
                  produced = kind.belowKinds.${spawn.produced} or null;
                  entry = {
                    inherit route;
                    stable = grounded && !(uncertain entry);
                    inherit
                      host
                      label
                      raw
                      children
                      ;
                    checkedNames = builtins.attrNames valid;
                    other = peers.${label} or null;
                    known = shape.value == "set" || shape.success && builtins.all (e: e.success) named;
                    claimed = builtins.mapAttrs (_: _: entry) records;
                    record = id: valid.${id} or (throw "gen-scope: claim ${id} withdrawn");
                    below =
                      if produced == null || produced.spawns == { } then
                        { }
                      else
                        builtins.mapAttrs (
                          id: _:
                          let
                            parent = if parseParent == null then null else parseParent id;
                            owner = placed [ id ] parent id;
                          in
                          if parent != null && (owner == null || owner.route != route || owner.label != label) then
                            { }
                          else
                            branch (entry.other.below.${id} or { }) [
                              route
                              label
                              id
                            ] entry.stable id (entry.record id) children.${id} produced
                        ) records;
                  };
                in
                entry
              ) kind.spawns;
            in
            entriesHere;
          flat =
            b:
            builtins.concatMap (e: [ e ] ++ builtins.concatMap flat (builtins.attrValues e.below)) (
              builtins.attrValues b
            );
          entries = builtins.concatMap flat (builtins.attrValues trees);
        in
        {
          inherit
            entries
            trees
            placed
            start
            select
            root
            ;
        };
      # An unplaced read cannot establish a name. Even a caught refusal can alter the returned keys.
      missing = host: id: throw "gen-scope: spawn '${host}' cannot place '${id}' without parseParent";
      names = run check.trees missing;
      byId = builtins.zipAttrsWith (_: es: es) (map (e: e.claimed) names.entries);
      # Resolve at the indexed origin, but with the live handle even inside a deferred field.
      check = run { } (
        host: id:
        let
          claimsFor = byId.${id} or [ ];
          other = (builtins.head claimsFor).other;
        in
        if claimsFor == [ ] || other == null || !(other.claimed ? ${id}) then
          missing host id
        else
          other.record id
      );
      uncertain =
        e:
        !e.known
        || !(e.other.known or false)
        || builtins.attrNames e.claimed != builtins.attrNames e.other.claimed;
    in
    {
      inherit byId;
      placement = id: parent: names.placed [ id ] parent id;
      unknown = builtins.filter uncertain names.entries;
    };

  resolve =
    {
      self,
      nodes,
      parseParent,
      # The registry's kinds, empty where no registry runs a spawn channel.
      kinds,
      # A host's composed children, its spawned ones and those its `nta` channel grew, its record given.
      spawnedAt,
      grownAt,
      identifier,
      isCircularDecl,
      namesHandle,
      trialReader,
      # `self.node` without the question of a second host, for the reads that hold the host and compare.
      resolveNode,
      channelOf,
      validated,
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
      grounded = parentGrounds {
        inherit
          nodes
          parseParent
          decodeNta
          ;
      };

      unreachable = id: throw "gen-scope: node '${id}' not reachable from roots";
      # The kinds below which an `nta` channel can grow a host that spawns. A grown child has its host's
      # kind, so one kind declares both; elsewhere the index holds every spawned id.
      grows = builtins.mapAttrs (
        _: k: (k.nta or { }) != { } && k.spawns != { } || builtins.any (l: grows.${l} or true) k.below
      ) kinds;
      # The first node carrying `id` that stands under a host an `nta` channel grew, `except` and what
      # stands below it left out. It enters only the channels such a host can stand in, so a lookup made
      # while a builder names its children runs no builder it does not need.
      search =
        except: id:
        let
          firstOf =
            f: ns:
            builtins.foldl' (acc: cid: if acc != null then acc else f cid ns.${cid}) null (
              builtins.attrNames ns
            );
          below =
            grown: pid: n:
            let
              kind = n._kind or kinds.${toString n.kind} or null;
              spawned = if kind.spawns == { } then { } else spawnedAt pid n;
              kids = if (kind.nta or { }) == { } then null else firstOf (below true) (grownAt pid n);
              enter =
                grown
                || builtins.any (l: grows.${kind.spawns.${l}.produced} or true) (builtins.attrNames kind.spawns);
            in
            if kind == null || pid == except || !(grown || grows.${kind.name} or true) then
              null
            else if grown && spawned ? ${id} then
              spawned.${id}
            else if kids != null then
              kids
            else if enter then
              firstOf (below grown) spawned
            else
              null;
          hit =
            if builtins.any (k: grows.${k}) (builtins.attrNames kinds) then
              firstOf (below false) nodes
            else
              null;
        in
        if hit == null then unreachable id else hit;
      index = claims {
        inherit
          validated
          spawnedAt
          parseParent
          self
          nodes
          kinds
          identifier
          isCircularDecl
          namesHandle
          trialReader
          ;
        minted = id: decodeNta id != null;
      };
      # Used without the domain check only when a caller already holds the record it will compare.
      first =
        id:
        let
          edge = builtins.head index.byId.${id};
        in
        if index.byId ? ${id} then
          edge.children.${id}
            or (throw "gen-scope: host '${edge.host}' spawn '${edge.label}' withdrew '${id}'. Supply parseParent.")
        else
          search null id;
      # A fallback can create a clash on a different key and thereby change this answer.
      certain =
        let
          u = builtins.head index.unknown;
          # A caught refusal has no trace. Report possible sources, never a guessed dependency.
          hint =
            let
              keys = builtins.filter (k: !(u.claimed ? ${k})) (builtins.attrNames index.byId);
              sets = builtins.partition (k: parseParent k != null) keys;
              show =
                ks:
                builtins.concatStringsSep ", " (
                  map (
                    k:
                    "${k} under ${
                      let
                        p = parseParent k;
                      in
                      if p == null then (builtins.head index.byId.${k}).host else p
                    }"
                  ) ks
                );
            in
            if parseParent == null || !u.known || sets.right == [ ] || sets.wrong == [ ] then
              ""
            else
              " Check reads inside placed records (${show sets.right}). Unplaced candidates: ${show sets.wrong}.";
          unique =
            id:
            let
              parent = if parseParent == null then null else parseParent id;
              origin = index.placement id parent;
              es = index.byId.${id};
              a = builtins.head es;
              b = builtins.elemAt es 1;
            in
            if parent != null then
              if origin == null then
                throw "gen-scope: '${id}' is placed at '${parent}', which does not spawn it. Correct parseParent to name the actual parent."
              else if !origin.stable then
                throw "gen-scope: placement of '${id}' at '${parent}' depends on uncertain spawn '${origin.label}'. Place its dependencies with parseParent."
              else
                true
            else if builtins.length es < 2 then
              true
            else if a.host != b.host then
              refuse id a.host b.host
            else if a.route != b.route then
              throw "gen-scope: distinct paths ${builtins.toJSON a.route} and ${builtins.toJSON b.route} both spawn '${id}'. Place their parents with parseParent."
            else
              builtins.seq a.checkedNames true;
        in
        assert builtins.all unique (builtins.attrNames index.byId);
        if index.unknown == [ ] then
          true
        else
          throw "gen-scope: names of host '${u.host}' spawn '${u.label}' cannot be known. Supply parseParent.${hint}";
      found = id: builtins.seq certain (first id);
      # The node `parseParent` places under `parentId`.
      under =
        id: parentId:
        if !(grounded { ${id} = true; } parentId) then
          throw "gen-scope: node '${id}' not reachable (parent: ${parentId}) — '${parentId}' does not resolve either: its `parseParent` chain reaches no root. A parent naming a node the scope cannot ground is the same user error as a parent that does not carry the child, and it is refused the same way."
        else
          let
            origin = index.placement id parentId;
          in
          if origin == null then
            throw "gen-scope: node '${id}' not reachable (parent: ${parentId})"
          else if !origin.stable then
            throw "gen-scope: placement of '${id}' at '${parentId}' depends on uncertain spawn '${origin.label}'. Place its dependencies with parseParent."
          else
            origin.children.${id} or (throw "gen-scope: node '${id}' not reachable (parent: ${parentId})");
    in
    {
      inherit under;
      record = resolveNode;
      inherit first found certain;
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
