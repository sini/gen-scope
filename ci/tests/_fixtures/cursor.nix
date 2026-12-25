scope: first:
let
  group = builtins.toJSON [
    "a"
    "b"
    "c"
  ];
  leaf = {
    g = {
      name = group;
      positions.k = [
        {
          attr = "defs";
          def = 0;
          at = [ "s" ];
        }
      ];
    };
    u = { };
  };
  branch = {
    g = null;
    u.b = {
      g = null;
      u.c = leaf;
    };
  };
  tree = {
    g = null;
    u = {
      a = branch;
      wrong = branch;
      unread = throw "unrelated sibling";
    };
  };
  kind = scope.mkKind {
    nta.x =
      _: id:
      if id != "r" then
        { }
      else
        [
          "indexed-groups/1"
          "pos"
          (_: v: v)
        ];
  } "raw";
  attrs = {
    children = _: _: { };
    defs = _: _: [ { s = 7; } ];
    pos = _: _: {
      x = [
        "indexed-groups/1"
        "json-path"
        tree
      ];
    };
    answer = self: id: (self.node id).id;
    probe = self: _: {
      byName = self.getNta "x" group "k" "answer";
      byStep = scope.ntaCursor self "x" first "b" "c" null "k" "answer";
    };
  };
  ev = scope.eval { } attrs {
    nodes.r = {
      id = "r";
      kind = "raw";
      decls = { };
      parent = null;
    };
    nodeOrder = [ "r" ];
    kinds = scope.mkKinds [ kind ];
  };
in
ev.get "r" "probe"
