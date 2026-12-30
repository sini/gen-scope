{ genScope, ... }:
let
  g = genScope;
  kid = g.mintNtaId {
    host = "h";
    name = "grow";
    group = "g";
    key = "k";
  };
  read = s: id: (s.node id).decls.at;
  caught =
    s:
    let
      r = builtins.tryEval (read s "seed");
    in
    if r.success then r.value else "pending";
  cell =
    hosts: placed: depth:
    let
      key = i: "P" + toString i;
      parent = i: if i == 0 then kid else key (i - 1);
      range = builtins.genList (i: i) (depth + 1);
      parents = builtins.listToAttrs (
        map (i: {
          name = key i;
          value = parent i;
        }) range
      );
      ev =
        g.eval { parseParent = id: if placed && id == "seed" then "a" else parents.${id} or null; }
          {
            imports = _: _: [ ];
            marks = _: _: [ ];
            children = _: _: { };
            at = read;
            sees = s: _: caught s;
            defs = _: _: [ { x = 1; } ];
          }
          (
            g.mkRoots {
              kinds = g.mkKinds (
                map (
                  i:
                  g.mkKind (
                    if i == depth then
                      { }
                    else
                      {
                        below = [ (key (i + 1)) ];
                        spawns.item = {
                          produced = key (i + 1);
                          builder = s: id: if id == key i then { ${key (i + 1)}.decls.at = caught s; } else { };
                        };
                      }
                  ) (key i)
                ) (map (i: depth - i) range)
                ++ [
                  (g.mkKind {
                    below = [ (key 0) ];
                    nta.grow =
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
                    spawns.item = {
                      produced = key 0;
                      builder =
                        s: id:
                        if id == "a" then
                          { seed.decls.at = "red"; }
                        else if id == kid then
                          { P0.decls.at = caught s; }
                        else
                          { };
                    };
                  } "host")
                ]
              );
              parentGraph = g.graph.nodes hosts;
              decls = {
                a = { };
                h = { };
              };
              kindById = {
                a = "host";
                h = "host";
              };
            }
          );
      name = key depth;
      held =
        builtins.foldl' (node: i: node._eval.derived-children.nodes.${key i}) (g.children ev kid).P0
          (builtins.tail range);
    in
    {
      expr = [
        (ev.get name "at")
        (ev.node name).decls.at
        (ev.get name "sees")
        held._eval.at
        held._eval.sees
        ev.allNodes.${name}.decls.at
      ];
      expected = builtins.genList (_: "red") 6;
    };
in
{
  flake.tests.grown-placement = builtins.listToAttrs (
    builtins.genList (
      i:
      let
        depth = builtins.div i 4;
        rev = (i - (builtins.div i 2) * 2) == 1;
        placed = (i - depth * 4) >= 2;
      in
      {
        name = "test-placement-${toString i}";
        value = cell (
          if rev then
            [
              "h"
              "a"
            ]
          else
            [
              "a"
              "h"
            ]
        ) placed depth;
      }
    ) 16
  );
}
