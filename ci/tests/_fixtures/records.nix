# Record types as scopes, for `subtypeOf`: read by `../neron-semantics.nix` (values) and
# `../../tests-error/calculus-and-resolution.nix` (messages). A field is a declaration, `R` extends a
# record and shadows left to right down the chain, and a type is a word, `{ ref; }` for another
# record, or `{ arg; res; }` for a function between two records.
{ genScope }:
let
  ref = r: { ref = r; };
  decls = {
    point2 = {
      x = "int";
      y = "int";
    };
    point3 = {
      x = "int";
      y = "int";
      z = "int";
    };
    empty = { };
    x = {
      x = "int";
    };
    xNum = {
      x = "num";
    };
    # `named` is `point2` with a name; `renamed` hides its `x`
    named = {
      name = "str";
    };
    namedFlat = {
      name = "str";
      x = "int";
      y = "int";
    };
    renamed = {
      x = "str";
    };
    renamedDeep = { };
    walled = { };
    diamond = { };
    left = {
      x = "int";
    };
    right = {
      x = "str";
    };
    titled = {
      x = "int";
      title = "a point";
    };
    # positions a type reaches
    holds2 = {
      at = ref "point2";
    };
    holds3 = {
      at = ref "point3";
    };
    from2to3 = {
      f = {
        arg = "point2";
        res = "point3";
      };
    };
    from3to2 = {
      f = {
        arg = "point3";
        res = "point2";
      };
    };
    # records that reach themselves
    list = {
      head = "int";
      tail = ref "list";
    };
    listNum = {
      head = "num";
      tail = ref "listNum";
    };
    even = {
      head = "int";
      tail = ref "odd";
    };
    odd = {
      head = "int";
      tail = ref "even";
    };
    lazy = {
      x = "int";
      other = throw "a field nobody asked for";
    };
    # hides whatever `broken` declares under `x`
    over = {
      x = "int";
    };
    broken = {
      x = "int";
      broken = true;
    };
    word = {
      x = "word";
    };
  };
  edges = {
    named = [ "point2" ];
    renamed = [ "point2" ];
    renamedDeep = [ "renamed" ];
    walled = [ "point2" ];
    over = [ "broken" ];
    diamond = [
      "left"
      "right"
    ];
  };
  self =
    genScope.eval { }
      {
        children = _: _: { };
        imports = _: _: [ ];
        edges-R = _: id: edges.${id} or [ ];
        marks =
          _: id:
          if id == "walled" then
            [
              {
                name = "wall";
                admits = label: label != "R";
              }
            ]
          else
            [ ];
      }
      (
        genScope.mkRoots {
          parentGraph = genScope.graph.nodes (builtins.attrNames decls);
          inherit decls;
        }
      );
  options = {
    wf = genScope.wellFormed {
      alphabet = [ "R" ];
      expression = "R*";
    };
    order = genScope.labelOrder {
      alphabet = [ "R" ];
      layers = [ [ "R" ] ];
      endOfPath = -1;
    };
    typeSubtype =
      { sub, super, ... }:
      if sub ? ref && super ? ref then
        [
          {
            sub = sub.ref;
            super = super.ref;
          }
        ]
      else if sub ? arg && super ? arg then
        [
          {
            sub = super.arg;
            super = sub.arg;
          }
          {
            sub = sub.res;
            super = super.res;
          }
        ]
      else if sub == "word" then
        "yes"
      else
        sub == super || sub == "int" && super == "num";
  };
in
{
  inherit self options;
  subtype = sub: super: genScope.subtypeOf options self { inherit sub super; };
}
