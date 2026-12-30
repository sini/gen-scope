{ genScope, genGraph }:
let
  F = import ./one-id-two-hosts.nix { inherit genScope genGraph; };
  inherit (F) run own exported;
  read = s: key: (s.node key).decls.at;
  has = s: key: (builtins.tryEval (read s key)).success;
  opt =
    s: key:
    let
      t = builtins.tryEval (read s key);
    in
    if t.success then t.value else "pending";
  get = ev: key: ev.get key "at";
  at = value: { decls.at = value; };
  backup = ev: get ev "backup@db";
  grownReader =
    past: opts:
    let
      host = if past then "n" else "db";
      reader = if past then "z" else "zeta";
      below = genScope.mintNtaId {
        inherit host;
        name = "grow";
        group = "g";
        key = "k";
      };
      base = F.grown (
        s: id:
        if id == reader then
          { "c-${read s "backup@${below}"}" = { }; }
        else if id == "m" then
          { "d-${read s "backup@db"}" = { }; }
        else
          own s id
      ) opts;
    in
    run (
      base
      // {
        hosts =
          if past then
            [
              "db"
              "m"
              "n"
              "z"
            ]
          else
            [
              "db"
              "zeta"
            ];
        hostExtra.nta.grow = s: id: if id == host then base.hostExtra.nta.grow s "db" else { };
      }
    );
  readers = [
    "b"
    "c"
    "d"
    "e"
  ];
  copies = builtins.listToAttrs (
    builtins.genList (i: {
      name = "copy${toString i}";
      value = builtins.elemAt readers i;
    }) 4
  );
  forward =
    opts:
    run {
      inherit opts;
      hosts = [ "a" ] ++ readers;
      builder =
        s: id:
        (builtins.listToAttrs (
          builtins.genList (i: {
            name = builtins.elemAt readers i;
            value = {
              "copy${toString i}" = at "x";
              "tag${toString i}-${read s (if i == 0 then "backup@a" else "copy${toString (i - 1)}")}" = at "ok";
            };
          }) 4
        )).${id} or (own s id);
    };
  pair =
    hosts: opts: other:
    run {
      inherit hosts opts;
      builder = s: id: if id == builtins.head hosts then own s id else other s id;
    };
  directions = {
    ascending = [
      "a"
      "b"
      "c"
    ];
    descending = [
      "c"
      "b"
      "a"
    ];
  };
  trio =
    hosts:
    let
      a = builtins.head hosts;
      b = builtins.elemAt hosts 1;
      c = builtins.elemAt hosts 2;
      make =
        opts: first: middle: last:
        run {
          inherit hosts opts;
          builder =
            s: id:
            if id == a then
              first
            else if id == b then
              middle s
            else
              last s;
        };
      seed = {
        seed = at "red";
      };
      chain =
        clash: opts:
        make opts (seed // (if clash then { final-blue = at "first"; } else { }))
          (s: { "mid-${opt s "seed"}" = at "blue"; })
          (s: {
            "final-${opt s "mid-red"}" = at "last";
          });
      placed.parseParent =
        key:
        {
          seed = a;
          mid-red = b;
        }
        .${key} or null;
      hidden =
        duplicate:
        make { } (seed // { prize = at "ok"; }) (s: if has s "seed" then { mid = at "ok"; } else { }) (
          s: if duplicate && has s "mid" then { prize = at "second"; } else { }
        );
      mid = s: { mid = at (opt s "seed"); };
      erased = s: builtins.seq (opt s "seed") { };
      fork =
        positive: constant:
        make { } { x = at "base"; } (s: if has s "q" == positive then { p = at "chosen"; } else { }) (
          s:
          if (if positive then has s "p" else has s "x" && !(has s "p") && !constant) then
            { q = at "other"; }
          else
            { }
        );
    in
    {
      inherit
        a
        b
        c
        hidden
        chain
        placed
        ;
      payload = opts: make opts { seed = at "payload"; } (s: { fixed = at (read s "seed"); }) (_: { });
      third = make { } seed mid (s: {
        "final-${opt s "mid"}" = at "done";
      });
      broken = make { } seed mid (_: throw "broken third");
      discarded = make { } seed erased erased;
      mutual = make { } seed (s: if opt s "right" == "ok" then { left = at "ok"; } else { }) (
        s: if opt s "left" == "ok" then { right = at "ok"; } else { }
      );
      mixed = fork false false;
      constant = fork false true;
      positive = fork true false;
    };
  language =
    mode: opts:
    run {
      inherit opts;
      hosts = [
        "a"
        "z"
      ];
      builder =
        s: id:
        let
          item = name: {
            inherit name;
            value = at name;
          };
          present = has s "seed";
        in
        if id == "a" then
          {
            seed = at "seed";
          }
          // (
            if mode == "bad" then
              {
                bad = (at "bad") // {
                  id = "wrong";
                };
              }
            else
              { }
          )
        else if mode == "order" then
          map item (
            if present then
              [
                "bKey"
                "aKey"
              ]
            else
              [
                "aKey"
                "bKey"
              ]
          )
        else if mode == "bad" then
          if present && !(has s "bad") then { real = at "real"; } else { ghost = at "ghost"; }
        else if present then
          { result = at "good"; }
        else
          {
            seed = at "second";
            result = at "fallback";
          };
    };
in
{
  inherit
    get
    exported
    pair
    read
    language
    ;
  dependent =
    double: parent:
    run {
      hosts = [
        "db"
        "web"
        "zeta"
      ];
      opts.parseParent = key: if key == "src" then parent else null;
      builder =
        s: id:
        if id == "db" then
          { src = at "D"; }
        else if id == "web" then
          if double then { src = at "W"; } else { }
        else
          let
            t = builtins.tryEval (read s "src");
          in
          {
            "copy-${if t.success then t.value else "fallback"}" = at "ok";
          };
    };
  nested = F.nested;
  programs = {
    copy = {
      host = "zeta";
      query = backup;
      expected = "db nightly";
      build =
        opts:
        run {
          inherit opts;
          hosts = [
            "db"
            "web"
            "zeta"
          ];
          builder = s: id: if id == "zeta" then { "copy of ${read s "backup@db"}" = { }; } else own s id;
        };
    };
    forward = {
      host = "b";
      build = forward;
      query = ev: [
        (get ev "backup@a")
        (get ev "tag3-x")
      ];
      expected = [
        "a nightly"
        "ok"
      ];
      opts.parseParent = id: (copies // { tag3-x = "e"; }).${id} or (genScope.parseParent id);
    };
    grown = {
      host = "zeta";
      query = backup;
      expected = "db nightly";
      build = grownReader false;
    };
    past-reader = {
      host = "m";
      query = backup;
      expected = "db nightly";
      build = grownReader true;
    };
  };
  caught = pair [ "db" "zeta" ] { } (
    s: _: { ${if has s "backup@db" then "found" else "backup@db"} = at "z"; }
  );
  trios = builtins.mapAttrs (_: trio) directions;
  deep =
    descending: depth:
    let
      key = i: "child${toString i}";
      host = i: "h${toString (if descending then 500 - i else 100 + i)}";
      count = depth + 2;
      index = builtins.listToAttrs (
        builtins.genList (i: {
          name = host i;
          value = i;
        }) count
      );
    in
    {
      reader = host (depth + 1);
      ev = run {
        hosts = builtins.genList host count;
        builder =
          s: id:
          let
            i = index.${id};
            previous = key (i - 1);
          in
          if i == 0 then
            { child0 = at "red"; }
          else if i <= depth then
            { ${key i} = at (read s previous); }
          else
            { "answer-${opt s previous}" = at "ok"; };
      };
    };
  # Three occurrences of P at different depths. Only the selected path supplies x.
  paths =
    first: target:
    let
      roots = [
        first
        "b"
        "c"
        "idle"
      ];
      all =
        v:
        builtins.listToAttrs (
          map (name: {
            inherit name;
            value = v;
          }) roots
        );
      edge = key: value: { ${key} = at value; };
      top =
        _: id:
        if id == first then
          edge "P" id
        else if id == "b" then
          edge "Q" id
        else if id == "c" then
          edge "R" id
        else
          { };
      step =
        s: id:
        let
          v = read s id;
        in
        if id == "P" then
          edge "x" v
        else if id == "Q" || id == "S" then
          edge "P" v
        else if id == "R" then
          edge "S" v
        else
          { };
      kind =
        name: produced: builder:
        genScope.mkKind {
          below = [ produced ];
          spawns.item = { inherit produced builder; };
        } name;
      kinds = genScope.mkKinds [
        (genScope.mkKind { } "leaf")
        (kind "three" "leaf" step)
        (kind "two" "three" step)
        (kind "one" "two" step)
        (kind "host" "one" top)
      ];
    in
    genScope.eval
      {
        parseParent =
          k:
          {
            P = target;
            Q = "b";
            R = "c";
            S = "R";
          }
          .${k} or null;
      }
      {
        imports = _: _: [ ];
        marks = _: _: [ ];
        children = _: _: { };
        at = read;
      }
      (
        genScope.mkRoots {
          inherit kinds;
          parentGraph = genScope.graph.nodes roots;
          decls = all { };
          kindById = all "host";
        }
      );
  # The dependency of a name can be hidden in a grown record. A failed tryEval's value
  # is false: interpolating it instead of handling failure is a Nix type error.
  viaSeed =
    placed: reads:
    let
      kid = genScope.mintNtaId {
        host = "h";
        name = "grow";
        group = "g";
        key = "k";
      };
      ev = run {
        hosts = [
          "a"
          "h"
          "z"
        ];
        opts = if placed then { parseParent = k: if k == "seed" then "a" else null; } else { };
        attrs.defs = s: id: [ { x.at = if id == "h" then read s "seed" else "-"; } ];
        hostExtra.nta.grow =
          _: id:
          if id == "h" then
            {
              g.k = [
                {
                  attr = "defs";
                  def = 0;
                  at = [ "x" ];
                }
              ];
            }
          else
            { };
        builder =
          s: id:
          if id == "a" then
            {
              seed = at "red";
              other = at "plain";
            }
          else if id == "z" then
            let
              t = builtins.tryEval ((builtins.head (s.node kid).decls.seed).value.at);
            in
            {
              "leaf-${
                if !reads then
                  "fixed"
                else if t.success then
                  t.value
                else
                  "pending"
              }" =
                at "done";
            }
          else
            { };
      };
    in
    {
      inherit ev kid;
      value = (builtins.head (ev.node kid).decls.seed).value.at;
    };
  orders = {
    first = [
      "a"
      "z"
    ];
    last = [
      "z"
      "a"
    ];
  };
  dead = _: _: throw "dead names";
  copy = good: s: id: { "copy-${read s "backup@${good}"}" = at id; };
}
