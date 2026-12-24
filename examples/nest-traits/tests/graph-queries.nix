{
  lib,
  genScope,
  nest,
  genSchema,
  aspects,
  genAlgebra,
  genGraph,
}:
{
  graph-queries =
    let
      inherit (nest) walkDom buildDomGraph;
      hostT = {
        name = "host";
        needs = [ ];
        neededBy = [ ];
        synth = [ ];
        class.nixos = _: _: null;
      };
      serverT = {
        name = "server";
        needs = [ ];
        neededBy = [ ];
        synth = [ ];
        class = { };
      };
      webT = {
        name = "web";
        needs = [ ];
        neededBy = [ ];
        synth = [ ];
        class = { };
      };
      lbT = {
        name = "lb";
        needs = [ ];
        neededBy = [ ];
        synth = [ ];
        class = { };
      };
      domNodes = walkDom {
        prod = {
          env = "production";
          lb = {
            is = [
              hostT
              lbT
              serverT
            ];
          };
          web-1 = {
            is = [
              hostT
              webT
              serverT
            ];
          };
          web-2 = {
            is = [
              hostT
              webT
              serverT
            ];
          };
        };
      };
      nodes = (buildDomGraph domNodes).nodes;

      # gen-graph's current API is accessor-based: queries take a graph descriptor
      # { nodes, edges, nodeData, parent } rather than a scope-engine node map.
      # `fromRegistry` adapts a scope-engine node map (id -> { decls, id, parent,
      # type }) into that accessor. `edges` reads import edges (I-label) that
      # gen-scope publishes the import targets as the record's `labelledEdges.I`; `parent` reads the P-edge target.
      importEdgesOf = _id: entry: entry.labelledEdges.I or [ ];
      parentOf = _id: entry: entry.parent;
      domGraph = genGraph.fromRegistry {
        parent = parentOf;
      } importEdgesOf nodes;
      mkImportGraph = nodeMap: genGraph.fromRegistry { } importEdgesOf nodeMap;
      importNodes = genScope.mkRoots {
        importGraph = genScope.graph.overlays [
          (genScope.graph.nodes [
            "lb"
            "web-1"
            "web-2"
          ])
          (genScope.graph.edge {
            from = "lb";
            to = "web-1";
          })
          (genScope.graph.edge {
            from = "lb";
            to = "web-2";
          })
        ];
      };
      importGraph = mkImportGraph importNodes.nodes;
    in
    {
      test-node-count = {
        expr = builtins.length domGraph.nodes;
        expected = 3;
      };

      test-select-web-nodes = {
        expr =
          let
            webNodes = genGraph.select domGraph (
              node: builtins.any (t: t.name == "web") (node.decls.is or [ ])
            );
          in
          builtins.sort builtins.lessThan webNodes;
        expected = [
          "prod.web-1"
          "prod.web-2"
        ];
      };

      test-select-lb-node = {
        expr = genGraph.select domGraph (node: builtins.any (t: t.name == "lb") (node.decls.is or [ ]));
        expected = [ "prod.lb" ];
      };

      test-all-nodes-are-leaves = {
        expr = genGraph.leaves domGraph;
        expected = [
          "prod.lb"
          "prod.web-1"
          "prod.web-2"
        ];
      };

      test-no-cycles = {
        expr = genGraph.cycles domGraph;
        expected = [ ];
      };

      test-parent-edges-in-nested-dom = {
        expr =
          let
            userT = {
              name = "user";
              needs = [ ];
              neededBy = [ ];
              synth = [ ];
              class = { };
            };
            nestedNodes = walkDom {
              igloo = {
                is = [ hostT ];
                users.tux = {
                  is = [ userT ];
                };
              };
            };
            nestedGraph = genGraph.fromRegistry {
              parent = parentOf;
            } importEdgesOf ((buildDomGraph nestedNodes).nodes);
            parentEdges = genGraph.materializeParents nestedGraph;
          in
          builtins.length (builtins.attrNames parentEdges);
        expected = 1;
      };

      test-flat-dom-no-parent-edges = {
        expr = builtins.length (builtins.attrNames (genGraph.materializeParents domGraph));
        expected = 0;
      };

      test-import-graph-reachable = {
        expr = builtins.sort builtins.lessThan (genGraph.reachableFrom importGraph "lb");
        expected = [
          "web-1"
          "web-2"
        ];
      };

      test-import-graph-dependents = {
        expr = genGraph.dependents { } importGraph "web-1";
        expected = [ "lb" ];
      };
    };
}
