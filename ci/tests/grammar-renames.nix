# THE GRAMMAR'S NAMES FOR THE SCOPE GRAPH (den-hoag-7gp66 P3 L2, rows 1, 10, 11 and 14).
#
# A node's category is its KIND and the scope graph's points are NODES, so the published names say
# so: `mkRoots` constructs the scope record, `nodesByKind` / `collectByKind` / the evaluated scope's
# `nodesOfKind` select by kind, a node record carries `kind`, a graph record carries `nodes`, and
# `mkRoots` takes the id → kind map as `kindById`. The prior names are not aliases: they do not
# exist (gen is pre-release, and a retired name is carried nowhere). The refusal TEXTS are pinned in
# `ci/tests-error.nix`'s `grammar-renames-refusals`; these are the boolean halves.
{ genScope, ... }:
let
  S = genScope;
  kinds = S.mkKinds [ (S.mkKind { } "host") ];
  scope = S.mkRoots {
    parentGraph = S.edge {
      from = "a";
      to = "r";
    };
    kindById.a = "host";
    inherit kinds;
  };
  ev = S.eval { } { children = _: _: { }; } scope;
  refused = v: !(builtins.tryEval (builtins.deepSeq v v)).success;
in
{
  flake.tests."grammar-renames" = {
    test-the-renamed-exports-are-the-only-names = {
      expr = {
        mkRoots = S ? mkRoots;
        nodesByKind = S ? nodesByKind;
        collectByKind = S ? collectByKind;
        buildRoots = S ? buildRoots;
        nodesByType = S ? nodesByType;
        collectByType = S ? collectByType;
      };
      expected = {
        mkRoots = true;
        nodesByKind = true;
        collectByKind = true;
        buildRoots = false;
        nodesByType = false;
        collectByType = false;
      };
    };

    test-the-evaluated-scope-publishes-nodesOfKind-only = {
      expr = {
        nodesOfKind = ev ? nodesOfKind;
        nodesOfType = ev ? nodesOfType;
      };
      expected = {
        nodesOfKind = true;
        nodesOfType = false;
      };
    };

    # Every constructor's record, the derived ones included: a field added to one builder and not
    # carried through `connect` / `overlays` shows on that builder's own record.
    test-a-graph-record-carries-nodes = {
      expr = builtins.mapAttrs (_: builtins.attrNames) {
        empty = S.empty;
        vertex = S.vertex "a";
        vertices = S.vertices [ "a" ];
        edge = S.edge {
          from = "a";
          to = "b";
        };
        star = S.star "r" [ "a" ];
        path = S.path [ "a" ];
        clique = S.clique [ "a" ];
        tree = S.tree {
          root = "r";
          children = [ ];
        };
      };
      expected =
        builtins.mapAttrs
          (_: _: [
            "edges"
            "nodes"
          ])
          {
            empty = 0;
            vertex = 0;
            vertices = 0;
            edge = 0;
            star = 0;
            path = 0;
            clique = 0;
            tree = 0;
          };
    };

    test-a-node-record-carries-its-kind = {
      expr = {
        fields = builtins.attrNames scope.nodes.a;
        inherit (scope.nodes.a) kind;
        rootKind = scope.nodes.r.kind;
      };
      expected = {
        fields = [
          "decls"
          "id"
          "kind"
          "parent"
        ];
        kind = "host";
        rootKind = null;
      };
    };

    # The kind selectors agree on the declared kind and differ on another: a bare re-binding that
    # answered every kind, or none, would not pass both.
    test-the-kind-selectors-select-by-kind = {
      expr = {
        byKind = builtins.attrNames (S.nodesByKind ev "host");
        ofKind = builtins.attrNames (ev.nodesOfKind "host");
        collected = S.collectByKind "host" (_: id: [ id ]) ev;
        other = builtins.attrNames (S.nodesByKind ev "leaf");
      };
      expected = {
        byKind = [ "a" ];
        ofKind = [ "a" ];
        collected = [ "a" ];
        other = [ ];
      };
    };

    # A6: the prior field name is an unknown option of `mkRoots`' closed door, refused catchably.
    test-mkRoots-refuses-the-field-types = {
      expr = {
        types = refused (S.mkRoots { types.a = "host"; });
        kindById = refused (
          S.mkRoots {
            parentGraph = S.vertex "a";
            kindById.a = "host";
            inherit kinds;
          }
        );
      };
      expected = {
        types = true;
        kindById = false;
      };
    };

    # Row 14: a node is a string at every constructor; another value is refused catchably.
    test-a-non-string-node-is-refused-at-each-constructor = {
      expr = {
        star = refused (S.star (x: x) [ "b" ]);
        starLeaf = refused (S.star "a" [ 1 ]);
        path = refused (S.path [ { } ]);
        vertex = refused (S.vertex null);
        clique = refused (
          S.clique [
            "a"
            [ ]
          ]
        );
        tree = refused (
          S.tree {
            root = 1;
            children = [ ];
          }
        );
      };
      expected = {
        star = true;
        starLeaf = true;
        path = true;
        vertex = true;
        clique = true;
        tree = true;
      };
    };

    test-control-string-nodes-build = {
      expr = {
        star = refused (S.star "a" [ "b" ]);
        path = refused (
          S.path [
            "a"
            "b"
            "c"
          ]
        );
        clique = refused (
          S.clique [
            "a"
            "b"
          ]
        );
        forest = refused (
          S.forest [
            {
              root = "a";
              children = [
                {
                  root = "b";
                  children = [ ];
                }
              ];
            }
          ]
        );
      };
      expected = {
        star = false;
        path = false;
        clique = false;
        forest = false;
      };
    };
  };
}
