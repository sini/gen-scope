{ genScope, genGraph }:
{
  armed,
  paired,
  via,
  blank ? false,
}:
let
  group = builtins.toJSON (if blank then [ "" ] else [ ]);
  child = genScope.mintNtaId {
    host = "r";
    name = "x";
    inherit group;
    key = "k";
  };
  edges = genGraph.mkDeclaredEdges (
    builtins.mapAttrs (_: map (genGraph.mkNodeRef (_: true))) {
      r = [ child ];
      ${child} = [ "r" ];
    }
  );
  positions.k = [
    {
      attr = "defs";
      def = 0;
      at = [ "s" ];
    }
  ];
  terminal = {
    name = group;
    inherit positions;
  };
  tree = {
    g = if blank then null else terminal;
    u = {
      unread = throw "unrelated branch forced";
    }
    // (
      if blank then
        {
          "" = {
            g = terminal;
            u = { };
          };
        }
      else
        { }
    );
  };
  kind = genScope.mkKind {
    nta.x =
      _: id:
      if id != "r" then
        { }
      else if paired then
        [
          "indexed-groups/1"
          "pos"
          (_: v: v)
        ]
      else
        { ${group} = positions; };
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
    answer = _: _: 7;
    probe =
      self: _:
      if !via then
        self.getNta "x" group "k" "answer"
      else if blank then
        self.ntaCursor "x" "" null "k" "answer"
      else
        self.ntaCursor "x" null "k" "answer";
  };
  ev = genScope.eval (if armed then { declaredDependencies = edges; } else { }) attrs {
    nodes.r = {
      id = "r";
      kind = "raw";
      decls = { };
      parent = null;
    };
    nodeOrder = [ "r" ];
    kinds = genScope.mkKinds [ kind ];
  };
in
ev.get "r" "probe"
