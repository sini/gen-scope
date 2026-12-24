s: quotient:
let
  carrier = {
    bottom = [ ];
    leq = a: b: builtins.all (x: builtins.elem x b) a;
    height = 3;
    inherit quotient;
  };
  ev =
    s.eval { parseParent = _: "r"; }
      {
        children = _: _: { };
        marks = _: _: [ ];
        edges-x = s.circular { inherit carrier; } (
          _: id: _:
          if id == "c" then [ "d" ] else [ ]
        );
      }
      (
        s.mkRoots {
          parentGraph = s.graph.node "r";
          kindById.r = "host";
          kinds = s.mkKinds [
            (s.mkKind { } "part")
            (s.mkKind {
              below = [ "part" ];
              spawns.parts = {
                produced = "part";
                builder = _: _: {
                  c.decls.v = 1;
                  d.decls.v = 2;
                };
              };
            } "host")
          ];
        }
      );
in
map (a: a.value)
  (s.resolve {
    wf = s.wellFormed {
      alphabet = [ "x" ];
      expression = "x";
    };
    dataFilter = n: n.decls.v;
  } ev "c").answers
