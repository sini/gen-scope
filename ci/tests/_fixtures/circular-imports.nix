genScope:
{ shadow, accumulate }:
let
  roots = genScope.mkRoots {
    parentGraph = genScope.graph.edge {
      from = "n";
      to = "p";
    };
    decls = {
      n = { };
      p.M = "m1";
      m1 = if shadow then { M = "m2"; } else { };
      m2 = { };
    };
  };
  binding =
    self: id:
    (genScope.resolve (
      genScope.neron
      // {
        mode = "visible";
        dataFilter = node: node.decls.M or null;
        group = "M";
      }
    ) self id).single
      "M";
  result = genScope.eval { parseParent = id: roots.nodes.${id}.parent; } {
    children = _: _: { };
    marks = _: _: [ ];
    inherit binding;
    imports =
      genScope.circular
        {
          carrier = {
            bottom = [ ];
            leq = a: b: builtins.all (x: builtins.elem x b) a;
            height = 2;
            quotient = false;
          };
        }
        (
          self: id: previous:
          if id != "n" then
            [ ]
          else
            let
              next = binding self id;
            in
            if !accumulate then
              [ next ]
            else if builtins.elem next previous then
              previous
            else
              previous ++ [ next ]
        );
  } roots;
in
{
  imports = result.get "n" "imports";
  binding = result.get "n" "binding";
}
