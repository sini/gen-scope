{ genScope, genGraph, ... }:
let
  F = import ./_fixtures/one-id-two-hosts.nix { inherit genScope genGraph; };
  inherit (builtins) elemAt genList substring;
  inherit (genScope) childrenIds mkKind;
  check = expected: expr: { inherit expected expr; };
  attempt = value: (builtins.tryEval (builtins.deepSeq value value)).value;
  read = s: key: (s.node key).decls.at;
  get = ev: key: attempt (ev.get key "at");
  leaf =
    s: key: fallback:
    let
      t = builtins.tryEval (read s key);
    in
    "leaf-${if t.success then t.value else fallback}";

  # A placed record can defer an unplaced read through several payloads.
  chain =
    reverse: placements:
    let
      n = builtins.stringLength placements;
      placed = i: substring i 1 placements == "1";
      host = i: builtins.substring i 1 (if reverse then "zyxwv" else "abcde");
      key = i: elemAt [ "seed" "mid" "next" "last" ] i;
      hosts = genList host (n + 1);
      table = f: builtins.listToAttrs (genList f n);
      parents = table (i: {
        name = key i;
        value = if placed i then host i else null;
      });
      ev = F.run {
        inherit hosts;
        opts.parseParent = id: parents.${id} or null;
        builder =
          s: id:
          (table (i: {
            name = host i;
            value.${key i}.decls.at = if i == 0 then "red" else read s (key (i - 1));
          })).${id} or {
            ${leaf s (key (n - 1)) "none"}.decls.at = "done";
          };
      };
      known = builtins.match "1+" placements != null;
      branch = i: [
        (host i)
        (if i == n then "leaf-red" else key i)
      ];
      ids = builtins.concatLists (genList branch (n + 1));
    in
    check
      {
        root = "host";
        own = [ "seed" ];
        seed = if placed 0 then "red" else false;
        local = [ (if known then "leaf-red" else "leaf-none") ];
        answer = if known then "done" else false;
        whole = if known then ids else false;
      }
      {
        root = (ev.node (host 0)).kind;
        own = childrenIds ev (host 0);
        seed = get ev "seed";
        local = childrenIds ev (host n);
        answer = get ev "leaf-red";
        whole = attempt ev.allNodeIds;
      };

  # Only the selected P supplies x. The reader's fallback happens to agree with a.
  nested =
    reverse: target: duplicate: placed: payload:
    let
      hosts = genList (i: substring i 1 (if reverse then "zba" else "abz")) 3;
      all = value: builtins.listToAttrs (map (name: { inherit name value; }) hosts);
      mid =
        s: id:
        let
          observed = if (builtins.tryEval (read s "leaf-b")).success then "yes" else "no";
          extra = if payload then { result.decls.at = observed; } else { };
        in
        if id == "z" then
          { reader = { }; } // extra
        else if duplicate || id == target then
          { P.decls.at = id; }
        else
          { };
      child =
        s: id:
        if id == "P" then
          { x.decls.at = read s id; }
        else if id == "reader" then
          { ${leaf s "x" "a"}.decls.at = "ok"; }
        else
          { };
      builds =
        label: produced: builder:
        mkKind {
          below = [ produced ];
          spawns.${label} = { inherit produced builder; };
        };
      kinds = genScope.mkKinds [
        (mkKind { } "L")
        (builds "leaf" "L" child "M")
        (builds "mid" "M" mid "H")
      ];
      opts.parseParent =
        id:
        {
          P = target;
          reader = "z";
          x = if placed then "P" else null;
        }
        .${id} or null;
      attrs = {
        imports = _: _: [ ];
        children = _: _: { };
        marks = _: _: [ ];
        at = read;
      };
      roots = genScope.mkRoots {
        inherit kinds;
        parentGraph = genScope.graph.nodes hosts;
        kindById = all "H";
        decls = all { };
      };
      ev = genScope.eval opts attrs roots;
      known = placed || target == "a";
      response = if target == "a" then "no" else "yes";
      descendants = {
        ${target} = [
          "P"
          "x"
        ];
        z = [
          "reader"
          "leaf-${target}"
        ]
        ++ (if payload then [ "result" ] else [ ]);
      };
      branch = id: [ id ] ++ (descendants.${id} or [ ]);
    in
    check
      {
        parent = target;
        owner = [ "P" ];
        x = if known then target else false;
        local = [ (if known then "leaf-${target}" else "leaf-a") ];
        answer = if known then "ok" else false;
        other = false;
        whole = if known && !duplicate then builtins.concatMap branch hosts else false;
        observed = if payload && known then response else false;
      }
      {
        parent = get ev "P";
        owner = childrenIds ev target;
        x = get ev "x";
        local = childrenIds ev "reader";
        answer = get ev "leaf-${target}";
        other = get ev (if target == "a" then "leaf-b" else "leaf-a");
        whole = attempt ev.allNodeIds;
        observed = if payload then get ev "result" else false;
      };
  placements = {
    neither = "00";
    mid = "01";
    seed = "10";
    both = "11";
    odd = "0101";
    even = "1010";
    all = "1111";
  };
  vary =
    yes: no: f:
    f yes true // f no false;
  forTarget =
    order: reverse: target:
    vary "duplicate" "single" (
      count: duplicate:
      vary "placed" "unplaced" (
        route: placed:
        vary "payload" "names" (
          mode: payload: {
            "test-${order}-${target}-${count}-${route}-${mode}" =
              nested reverse target duplicate placed
                payload;
          }
        )
      )
    );
in
{
  flake.tests.partial-placement = vary "reverse" "forward" (
    order: reverse:
    builtins.foldl' (
      acc: name: acc // { "test-${order}-${name}" = chain reverse placements.${name}; }
    ) { } (builtins.attrNames placements)
    // forTarget order reverse "a"
    // forTarget order reverse "b"
  );
}
