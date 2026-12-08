{ lib, genScope, ... }:
{
  flake.tests."graph" = {
    test-empty = {
      expr = genScope.graph.empty;
      expected = {
        nodes = [ ];
        edges = [ ];
      };
    };

    test-node = {
      expr = genScope.graph.node "a";
      expected = {
        nodes = [ "a" ];
        edges = [ ];
      };
    };

    test-edge = {
      expr = genScope.graph.edge {
        from = "a";
        to = "b";
      };
      expected = {
        nodes = [
          "a"
          "b"
        ];
        edges = [
          {
            from = "a";
            to = "b";
          }
        ];
      };
    };

    test-overlay-vertices = {
      expr = (genScope.graph.overlay (genScope.graph.node "a") (genScope.graph.node "b")).nodes;
      expected = [
        "a"
        "b"
      ];
    };

    test-overlay-edges = {
      expr =
        (genScope.graph.overlay
          (genScope.graph.edge {
            from = "a";
            to = "b";
          })
          (
            genScope.graph.edge {
              from = "c";
              to = "d";
            }
          )
        ).edges;
      expected = [
        {
          from = "a";
          to = "b";
        }
        {
          from = "c";
          to = "d";
        }
      ];
    };

    test-connect-cross-product = {
      expr =
        (genScope.graph.connect {
          from = (genScope.graph.node "a");
          to = (genScope.graph.node "b");
        }).edges;
      expected = [
        {
          from = "a";
          to = "b";
        }
      ];
    };

    test-connect-multi = {
      expr =
        builtins.length
          (genScope.graph.connect {
            from = (
              genScope.graph.nodes [
                "a"
                "b"
              ]
            );
            to = (
              genScope.graph.nodes [
                "c"
                "d"
              ]
            );
          }).edges;
      expected = 4;
    };

    test-nodes = {
      expr =
        (genScope.graph.nodes [
          "x"
          "y"
          "z"
        ]).nodes;
      expected = [
        "x"
        "y"
        "z"
      ];
    };

    test-path = {
      expr =
        (genScope.graph.path [
          "a"
          "b"
          "c"
        ]).edges;
      expected = [
        {
          from = "a";
          to = "b";
        }
        {
          from = "b";
          to = "c";
        }
      ];
    };

    test-path-single = {
      expr = genScope.graph.path [ "a" ];
      expected = {
        nodes = [ "a" ];
        edges = [ ];
      };
    };

    test-path-empty = {
      expr = genScope.graph.path [ ];
      expected = {
        nodes = [ ];
        edges = [ ];
      };
    };

    test-circuit = {
      expr =
        (genScope.graph.circuit [
          "a"
          "b"
          "c"
        ]).edges;
      expected = [
        {
          from = "a";
          to = "b";
        }
        {
          from = "b";
          to = "c";
        }
        {
          from = "c";
          to = "a";
        }
      ];
    };

    test-star = {
      expr =
        builtins.sort (a: b: a.from < b.from)
          (genScope.graph.star "center" [
            "l1"
            "l2"
          ]).edges;
      expected = [
        {
          from = "l1";
          to = "center";
        }
        {
          from = "l2";
          to = "center";
        }
      ];
    };

    test-gmap = {
      expr = genScope.graph.gmap (x: "${x}-mapped") (
        genScope.graph.edge {
          from = "a";
          to = "b";
        }
      );
      expected = {
        nodes = [
          "a-mapped"
          "b-mapped"
        ];
        edges = [
          {
            from = "a-mapped";
            to = "b-mapped";
          }
        ];
      };
    };

    test-induce = {
      expr = genScope.graph.induce (x: x != "b") (
        genScope.graph.path [
          "a"
          "b"
          "c"
        ]
      );
      expected = {
        nodes = [
          "a"
          "c"
        ];
        edges = [ ];
      };
    };

    test-transpose = {
      expr =
        (genScope.graph.transpose (
          genScope.graph.edge {
            from = "a";
            to = "b";
          }
        )).edges;
      expected = [
        {
          from = "b";
          to = "a";
        }
      ];
    };

    test-overlays = {
      expr =
        (genScope.graph.overlays [
          (genScope.graph.node "a")
          (genScope.graph.node "b")
          (genScope.graph.node "c")
        ]).nodes;
      expected = [
        "a"
        "b"
        "c"
      ];
    };

    # `clique` had NO denotation cell at all, which was measured rather than noticed: the
    # constructor was rewritten from `foldl' connect empty` to an indexed cross product to take its
    # cost from cubic to its output, and a seeded direction swap in the new body left the suite at
    # 893/893. The cost oracle is `ci/bench/graph-clique.sh` and it caught that swap through its
    # cross-arm digest — but it is a manual instrument, so the VALUE is pinned here.
    #
    # The whole record is asserted, not just `nodes`: the edge SEQUENCE is what the fold produced
    # and what the index pass reproduces — grouped by target ascending, then by source — and a
    # rewrite that kept the edge SET while reordering it is the failure this shape catches and an
    # `hasEdge` conjunction would not.
    test-clique = {
      expr = genScope.graph.clique [
        "a"
        "b"
        "c"
      ];
      expected = {
        nodes = [
          "a"
          "b"
          "c"
        ];
        edges = [
          {
            from = "a";
            to = "b";
          }
          {
            from = "a";
            to = "c";
          }
          {
            from = "b";
            to = "c";
          }
        ];
      };
    };

    # The base case the index pass has to get right on its own: `genList` over an empty vertex list
    # yields no indices at all, where the fold reached `empty` by never stepping.
    test-clique-empty = {
      expr = genScope.graph.clique [ ];
      expected = {
        nodes = [ ];
        edges = [ ];
      };
    };

    test-hasNode-true = {
      expr = genScope.graph.hasNode "a" (
        genScope.graph.edge {
          from = "a";
          to = "b";
        }
      );
      expected = true;
    };

    test-hasNode-false = {
      expr = genScope.graph.hasNode "c" (
        genScope.graph.edge {
          from = "a";
          to = "b";
        }
      );
      expected = false;
    };

    test-hasEdge-true = {
      expr = genScope.graph.hasEdge "a" "b" (
        genScope.graph.edge {
          from = "a";
          to = "b";
        }
      );
      expected = true;
    };

    test-hasEdge-false = {
      expr = genScope.graph.hasEdge "b" "a" (
        genScope.graph.edge {
          from = "a";
          to = "b";
        }
      );
      expected = false;
    };

    test-removeNode = {
      expr = genScope.graph.removeNode "b" (
        genScope.graph.path [
          "a"
          "b"
          "c"
        ]
      );
      expected = {
        nodes = [
          "a"
          "c"
        ];
        edges = [ ];
      };
    };

    test-removeEdge = {
      expr =
        (genScope.graph.removeEdge "a" "b" (
          genScope.graph.path [
            "a"
            "b"
            "c"
          ]
        )).edges;
      expected = [
        {
          from = "b";
          to = "c";
        }
      ];
    };
  };
}
