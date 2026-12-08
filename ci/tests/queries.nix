{ lib, genScope, ... }:
let
  # A FLAT kind vocabulary: names, and no order between them, so no kind expands into another.
  # These fixtures declare types and never spawn, which is exactly what an empty `below` says.
  flatKinds = names: genScope.mkKinds (map (name: genScope.mkKind { } name) names);

  inherit (genScope)
    parent
    children
    childrenIds
    ancestors
    siblings
    descendants
    nodesByKind
    ;

  # Tree: root → {a, b}; a → {c}
  roots = genScope.mkRoots {
    kinds = flatKinds [
      "env"
      "host"
      "user"
    ];
    parentGraph = genScope.graph.overlays [
      (genScope.graph.edge {
        from = "a";
        to = "root";
      })
      (genScope.graph.edge {
        from = "b";
        to = "root";
      })
      (genScope.graph.edge {
        from = "c";
        to = "a";
      })
    ];
    importGraph = genScope.graph.empty;
    decls = {
      root = { };
      a = { };
      b = { };
      c = { };
    };
    kindById = {
      root = "env";
      a = "host";
      b = "host";
      c = "user";
    };
  };

  result =
    genScope.eval
      {
        parseParent = id: (roots.nodes.${id} or { parent = null; }).parent;
      }
      {
        children = self: id: lib.filterAttrs (_: n: n.parent == id) roots.nodes;
        imports = self: id: [ ];
      }
      roots;
in
{
  flake.tests."queries" = {
    test-parent-of-child = {
      expr = parent result "a";
      expected = "root";
    };

    test-parent-of-root = {
      expr = parent result "root";
      expected = null;
    };

    test-children-of-root = {
      expr = builtins.sort builtins.lessThan (builtins.attrNames (children result "root"));
      expected = [
        "a"
        "b"
      ];
    };

    test-children-of-leaf = {
      expr = builtins.attrNames (children result "c");
      expected = [ ];
    };

    test-childrenIds = {
      expr = builtins.sort builtins.lessThan (childrenIds result "root");
      expected = [
        "a"
        "b"
      ];
    };

    test-ancestors-of-c = {
      expr = ancestors result "c";
      expected = [
        "a"
        "root"
      ];
    };

    test-ancestors-of-root = {
      expr = ancestors result "root";
      expected = [ ];
    };

    test-siblings-of-a = {
      expr = siblings result "a";
      expected = [ "b" ];
    };

    test-siblings-of-root = {
      expr = siblings result "root";
      expected = [ ];
    };

    test-descendants-of-root = {
      expr = builtins.sort builtins.lessThan (descendants result "root");
      expected = [
        "a"
        "b"
        "c"
      ];
    };

    test-descendants-of-a = {
      expr = descendants result "a";
      expected = [ "c" ];
    };

    test-descendants-of-leaf = {
      expr = descendants result "c";
      expected = [ ];
    };

    test-nodesByKind-host = {
      expr = builtins.sort builtins.lessThan (builtins.attrNames (nodesByKind result "host"));
      expected = [
        "a"
        "b"
      ];
    };

    test-nodesByKind-user = {
      expr = builtins.attrNames (nodesByKind result "user");
      expected = [ "c" ];
    };

    test-nodesByKind-missing = {
      expr = nodesByKind result "nonexistent";
      expected = { };
    };
  };
}
