{
  description = "gen-scope demo: algebraic graphs, scope resolution, HOAG evaluation";

  inputs = {
    nixpkgs.url = "https://channels.nixos.org/nixos-unstable/nixexprs.tar.xz";
  };

  outputs =
    { nixpkgs, ... }:
    let
      lib = nixpkgs.lib;
      genScope = import ../.. { };

      # Neron's D < I < P under the one calculus: `neron` (WFL `parent* imports?`, order
      # $ < imports < parent), mode "visible", one competition group, and its `single` answer.
      nearest =
        {
          wf ? genScope.neron.wf,
          order ? genScope.neron.order,
        }:
        dataFilter: self: id:
        (genScope.resolve {
          inherit wf order dataFilter;
          mode = "visible";
          group = "k";
        } self id).single
          "k";
      # Every resolution, one per acyclic path (mode "witnesses", Neron Fig. 3 rule R).
      resolutions =
        {
          wf ? genScope.neron.wf,
        }:
        dataFilter: self: id:
        (genScope.resolve {
          inherit wf dataFilter;
          mode = "witnesses";
        } self id).answers;
      # Transitive imports: the WFL `parent* imports*`.
      transitiveWf = genScope.wellFormed {
        alphabet = [
          "parent"
          "imports"
        ];
        expression = "parent* imports*";
      };
    in
    {

      # ===================================================================
      # 1. ALGEBRAIC GRAPH CONSTRUCTION (Mokhov 2017)
      #
      # Four primitives -- empty, vertex, overlay, connect -- form an
      # algebra where overlay is a commutative idempotent monoid and
      # connect distributes over overlay (Mokhov 2017 §3.1).
      # ===================================================================

      # 1a. Core primitives
      graphPrimitives =
        let
          # Overlay: union of vertices and edges (commutative, associative, idempotent)
          g1 = genScope.graph.overlay (genScope.graph.node "a") (genScope.graph.node "b");
          # Connect: overlay + cross-product edges from left to right
          g2 = genScope.graph.connect {
            from = (genScope.graph.node "a");
            to = (genScope.graph.node "b");
          };
        in
        {
          overlay-vertices = g1.nodes; # [ "a" "b" ]
          overlay-edges = g1.edges; # [] -- no edges from overlay
          connect-edges = g2.edges; # [ { from = "a"; to = "b"; } ]
        };

      # 1b. Derived constructors (Mokhov 2017 §2.2, §5.1)
      graphDerived =
        let
          # star: fan-in from leaves to center
          s = genScope.graph.star "hub" [
            "spoke1"
            "spoke2"
            "spoke3"
          ];
          # path: sequential chain a -> b -> c -> d
          p = genScope.graph.path [
            "a"
            "b"
            "c"
            "d"
          ];
          # circuit: path + back-edge from last to first
          c = genScope.graph.circuit [
            "x"
            "y"
            "z"
          ];
          # clique: fully connected -- n vertices, n*(n-1)/2 edges
          k = genScope.graph.clique [
            "1"
            "2"
            "3"
          ];
          # tree: recursive { root, children } structure
          t = genScope.graph.tree {
            root = "ceo";
            children = [
              {
                root = "vp-eng";
                children = [
                  {
                    root = "team-lead";
                    children = [ ];
                  }
                ];
              }
              {
                root = "vp-sales";
                children = [ ];
              }
            ];
          };
          # forest: multiple trees
          f = genScope.graph.forest [
            {
              root = "tree-a";
              children = [
                {
                  root = "leaf-1";
                  children = [ ];
                }
              ];
            }
            {
              root = "tree-b";
              children = [
                {
                  root = "leaf-2";
                  children = [ ];
                }
              ];
            }
          ];
          # edges: bulk construction from list
          e = genScope.graph.edges [
            {
              from = "src";
              to = "mid";
            }
            {
              from = "mid";
              to = "dst";
            }
          ];
          # overlays: fold a list of graphs
          o = genScope.graph.overlays [
            (genScope.graph.node "isolated-1")
            (genScope.graph.node "isolated-2")
            (genScope.graph.edge {
              from = "linked-a";
              to = "linked-b";
            })
          ];
        in
        {
          star-edge-count = builtins.length s.edges; # 3
          path-has-chain = genScope.graph.hasEdge "b" "c" p; # true
          circuit-has-back = genScope.graph.hasEdge "z" "x" c; # true
          clique-edge-count = builtins.length k.edges; # 3
          tree-has-depth = genScope.graph.hasEdge "team-lead" "vp-eng" t; # true
          forest-independent = !(genScope.graph.hasEdge "tree-a" "tree-b" f); # true
          edges-count = builtins.length e.edges; # 2
          overlays-vertex-count = builtins.length (lib.unique o.nodes); # 4
        };

      # 1c. Transformations (Mokhov 2017 §5.2-5.5)
      graphTransformations =
        let
          g = genScope.graph.path [
            "a"
            "b"
            "c"
          ];
          # gmap: rename all vertices
          mapped = genScope.graph.gmap (v: "prefix-${v}") g;
          # transpose: flip all edges
          flipped = genScope.graph.transpose g;
          # induce: subgraph matching predicate
          filtered = genScope.graph.induce (v: v != "b") g;
          # removeNode: drop a node and its edges
          removed = genScope.graph.removeNode "b" g;
          # removeEdge: drop a single edge
          snipped = genScope.graph.removeEdge "a" "b" g;
        in
        {
          gmap-vertex = builtins.head mapped.nodes; # "prefix-a"
          transpose-reversed = genScope.graph.hasEdge "b" "a" flipped; # true
          induce-no-b = !(genScope.graph.hasNode "b" filtered); # true
          remove-vertex-no-edges = filtered.edges == [ ]; # true (both edges touched b)
          remove-edge-keeps-bc = genScope.graph.hasEdge "b" "c" snipped; # true
          remove-edge-drops-ab = !(genScope.graph.hasEdge "a" "b" snipped); # true
        };

      # ===================================================================
      # 2. SCOPE GRAPH CONSTRUCTION (Neron 2015 §2, Mokhov 2017 §7)
      #
      # Scope graphs model name resolution. Parent (P) edges encode
      # lexical nesting, import (I) edges encode cross-scope visibility.
      # mkRoots constructs the node map and its declared vertex order from algebraic graphs.
      # ===================================================================

      scopeGraphBasic =
        let
          # A university: faculties contain departments contain labs
          parentGraph = genScope.graph.overlays [
            (genScope.graph.star "university" [
              "faculty:cs"
              "faculty:math"
            ])
            (genScope.graph.star "faculty:cs" [
              "dept:pl"
              "dept:systems"
            ])
            (genScope.graph.edge {
              from = "lab:types";
              to = "dept:pl";
            })
          ];

          # PL department imports from math faculty (cross-scope visibility)
          importGraph = genScope.graph.edge {
            from = "dept:pl";
            to = "faculty:math";
          };

          nodes = genScope.mkRoots {
            inherit parentGraph importGraph;
            decls = {
              university = {
                name = "TU Delft";
                country = "NL";
              };
              "faculty:cs" = {
                dean = "Prof. Visser";
              };
              "faculty:math" = {
                dean = "Prof. Mokhov";
                specialty = "algebra";
              };
              "dept:pl" = {
                focus = "scope graphs";
              };
              "dept:systems" = {
                focus = "networks";
              };
              "lab:types" = {
                head = "Dr. Neron";
              };
            };
            kinds = genScope.mkKinds (
              map (name: genScope.mkKind { } name) [
                "institution"
                "faculty"
                "department"
                "lab"
              ]
            );
            kindById = {
              university = "institution";
              "faculty:cs" = "faculty";
              "faculty:math" = "faculty";
              "dept:pl" = "department";
              "dept:systems" = "department";
              "lab:types" = "lab";
            };
          };
        in
        {
          # Parent edges create tree structure
          lab-parent = nodes.nodes."lab:types".parent; # "dept:pl"
          cs-children = builtins.sort builtins.lessThan (
            builtins.attrNames (lib.filterAttrs (_: n: n.parent == "faculty:cs") nodes.nodes)
          );
          # -> [ "dept:pl" "dept:systems" ]

          # Import edges stored in decls.__edges.I
          pl-imports = nodes.nodes."dept:pl".decls.__edges.I or [ ]; # [ "faculty:math" ]

          # Types tag nodes for typed queries
          lab-type = nodes.nodes."lab:types".kind; # "lab"

          # Node fields
          pl-decls = builtins.removeAttrs nodes.nodes."dept:pl".decls [ "__edges" ]; # { focus = "scope graphs"; }
          pl-id = nodes.nodes."dept:pl".id; # "dept:pl"
        };

      # ===================================================================
      # 3. STRUCTURAL QUERIES (safe during HOAG synthesis)
      # ===================================================================

      structuralQueries =
        let
          parentGraph = genScope.graph.overlays [
            (genScope.graph.star "root" [
              "a"
              "b"
            ])
            (genScope.graph.star "a" [
              "a1"
              "a2"
            ])
            (genScope.graph.edge {
              from = "a1x";
              to = "a1";
            })
          ];
          nodes = genScope.mkRoots {
            inherit parentGraph;
            kinds = genScope.mkKinds (
              map (name: genScope.mkKind { } name) [
                "org"
                "team"
                "person"
                "pet"
              ]
            );
            kindById = {
              root = "org";
              a = "team";
              b = "team";
              a1 = "person";
              a2 = "person";
              a1x = "pet";
            };
          };
          result = genScope.eval { } {
            children = _self: id: lib.filterAttrs (_: n: n.parent == id) nodes.nodes;
            imports = _self: _id: [ ];
          } nodes;
        in
        {
          parent = genScope.parent result "a1"; # "a"
          children = builtins.attrNames (genScope.children result "a"); # [ "a1" "a2" ]
          ancestors = genScope.ancestors result "a1x"; # [ "a1" "a" "root" ]
          siblings = genScope.siblings result "a1"; # [ "a2" ]
          descendants = builtins.sort builtins.lessThan (genScope.descendants result "root");
          # -> [ "a" "a1" "a1x" "a2" "b" ]

          # Boolean predicates
          is-ancestor = genScope.isAncestor result "root" "a1x"; # true
          is-not-ancestor = genScope.isAncestor result "b" "a1x"; # false
          is-descendant = genScope.isDescendant result "a1x" "root"; # true

          # Typed queries
          teams = builtins.sort builtins.lessThan (builtins.attrNames (genScope.nodesByKind result "team"));
          # -> [ "a" "b" ]
        };

      # ===================================================================
      # 4. NAME RESOLUTION (Neron 2015 §2.3-2.4, §5)
      #
      # Resolution follows specificity ordering D < I < P:
      # local declarations beat imports, imports beat parent scope.
      # Well-formedness P*.I* prevents parent-walking after imports.
      # ===================================================================

      nameResolution =
        let
          nodes = genScope.mkRoots {
            parentGraph =
              genScope.graph.overlay
                (genScope.graph.edge {
                  from = "inner";
                  to = "outer";
                })
                (
                  genScope.graph.edge {
                    from = "deep";
                    to = "inner";
                  }
                );
            importGraph = genScope.graph.edge {
              from = "inner";
              to = "lib";
            };
            decls = {
              outer = {
                color = "blue";
                size = "large";
              };
              inner = {
                color = "green";
              }; # shadows outer's color
              deep = { };
              lib = {
                color = "red";
                tool = "hammer";
              };
            };
          };
          result = genScope.eval { } {
            children = _self: id: lib.filterAttrs (_: n: n.parent == id) nodes.nodes;
            imports = _self: id: (_self.node id).decls.__edges.I or [ ];
            # The boundary-mark floor `resolve` reads at every edge source; `[ ]` states none.
            marks = _self: _id: [ ];
          } nodes;
        in
        {
          # shadow (Neron §5 Def. 1): inner keys suppress outer
          shadow-merge = genScope.shadow {
            inner = {
              a = 1;
              b = 2;
            };
            outer = {
              a = 99;
              c = 3;
            };
          };
          # -> { a = 1; b = 2; c = 3; }

          # resolve: the one calculus, under the Neron preset — D < I < P is `neron.order`
          # ($ < imports < parent), read by mode "visible". inner declares green, imports red from
          # lib and inherits blue from outer; the local declaration wins.
          resolve-local-wins =
            (genScope.resolve (
              genScope.neron
              // {
                mode = "visible";
                dataFilter = n: n.decls.color or null;
                group = "color";
              }
            ) result "inner").single
              "color"; # -> "green"

          # The nearest declaration (van Antwerpen §2.1, under the Neron preset)
          # inner has local color=green, import color=red, parent color=blue
          # D < I means local green wins
          query-inner-color = nearest { } (n: n.decls.color or null) result "inner"; # -> "green"

          # deep has no local color, no imports, walks parent to inner (green)
          query-deep-inherits = nearest { } (n: n.decls.color or null) result "deep"; # -> "green"

          # Import-only: tool comes from import (lib has tool)
          query-import-tool = nearest { } (n: n.decls.tool or null) result "inner"; # -> "hammer"

          # inherit': walks parent chain (Neron §2.3)
          inherit-size = genScope.inherit' { } (n: n.decls.size or null) result "deep"; # -> "large" (deep -> inner -> outer)
        };

      # ===================================================================
      # 5. REACHABILITY AND AMBIGUITY (Neron 2015 §2.3, van Antwerpen 2018)
      # ===================================================================

      ambiguityDetection =
        let
          nodes = genScope.mkRoots {
            parentGraph = genScope.graph.edge {
              from = "scope";
              to = "parent";
            };
            importGraph = genScope.graph.edge {
              from = "scope";
              to = "imported";
            };
            decls = {
              parent = {
                name = "from-parent";
              };
              scope = {
                name = "from-local";
              };
              imported = {
                name = "from-import";
              };
            };
          };
          result = genScope.eval { } {
            children = _self: id: lib.filterAttrs (_: n: n.parent == id) nodes.nodes;
            imports = _self: id: (_self.node id).decls.__edges.I or [ ];
            # The boundary-mark floor `resolve` reads at every edge source; `[ ]` states none.
            marks = _self: _id: [ ];
          } nodes;
          # An ambiguity is more than one DISTINCT declaring node among the resolutions (Neron
          # §2.2) — one declaration reached along several paths is one.
          ambiguous =
            id:
            builtins.length (lib.unique (map (a: a.node) (resolutions { } (n: n.decls.name or null) result id)))
            > 1;
        in
        {
          all-reachable = builtins.sort builtins.lessThan (
            map (a: a.value) (resolutions { } (n: n.decls.name or null) result "scope")
          );

          is-ambiguous = ambiguous "scope"; # -> true

          not-ambiguous = ambiguous "parent"; # -> false
        };

      # ===================================================================
      # 6. VISIBILITY POLICIES (Neron 2015 §2.5, van Antwerpen 2018 §2.1)
      # ===================================================================

      visibilityPolicies =
        let
          nodes = genScope.mkRoots {
            parentGraph = genScope.graph.nodes [
              "modA"
              "modB"
              "modC"
            ];
            importGraph =
              genScope.graph.overlay
                (genScope.graph.edge {
                  from = "modA";
                  to = "modB";
                })
                (
                  genScope.graph.edge {
                    from = "modB";
                    to = "modC";
                  }
                );
            decls = {
              modA = {
                x = "local-A";
              };
              modB = {
                x = "from-B";
                y = "from-B";
              };
              modC = {
                y = "from-C";
                z = "deep-C";
              };
            };
          };
          result = genScope.eval { } {
            children = _self: id: lib.filterAttrs (_: n: n.parent == id) nodes.nodes;
            imports = _self: id: (_self.node id).decls.__edges.I or [ ];
            # The boundary-mark floor `resolve` reads at every edge source; `[ ]` states none.
            marks = _self: _id: [ ];
          } nodes;
        in
        {
          non-transitive = nearest { } (n: n.decls.z or null) result "modA";

          transitive = nearest { wf = transitiveWf; } (n: n.decls.z or null) result "modA";

          # Two declarers on one transitive route: the NEARER shadows the farther. `modB` and
          # `modC` both declare `y`; `modA` reaches `modB` along `imports` and `modC` along
          # `imports imports`, and the visibility order ranks `$` before `imports`, so the one-step
          # path is strictly more specific (van Antwerpen 2018 Fig. 1). An AMBIGUITY is two origins
          # in the minimal set; this one has one.
          transitive-nearer-shadows = nearest { wf = transitiveWf; } (n: n.decls.y or null) result "modA"; # -> "from-B"

          # Every resolution, unshadowed (Neron 2015 Fig. 3, rule R): the choice at the call site.
          transitive-read-in-full = map (a: a.value) (
            resolutions { wf = transitiveWf; } (n: n.decls.y or null) result "modA"
          ); # -> [ "from-B" "from-C" ]

          # Imports before the local declaration: `imports` < `$` < `parent`, through an empty
          # middle rank.
          include-semantics = nearest {
            order = genScope.labelOrder {
              alphabet = [
                "parent"
                "imports"
              ];
              layers = [
                [ "imports" ]
                [ ]
                [ "parent" ]
              ];
              endOfPath = 1;
            };
          } (n: n.decls.x or null) result "modA";
        };

      # ===================================================================
      # 7. CYCLE PREVENTION: ACYCLIC RESOLUTION PATHS (NR-Cons, seen scopes)
      # ===================================================================

      seenImports =
        let
          nodes = genScope.mkRoots {
            parentGraph = genScope.graph.nodes [
              "a"
              "b"
            ];
            importGraph =
              genScope.graph.overlay
                (genScope.graph.edge {
                  from = "a";
                  to = "b";
                })
                (
                  genScope.graph.edge {
                    from = "b";
                    to = "a";
                  }
                );
            decls = {
              a = {
                val = "from-a";
              };
              b = {
                val = "from-b";
              };
            };
          };
          result = genScope.eval { } {
            children = _self: id: lib.filterAttrs (_: n: n.parent == id) nodes.nodes;
            imports = _self: id: (_self.node id).decls.__edges.I or [ ];
            # The boundary-mark floor `resolve` reads at every edge source; `[ ]` states none.
            marks = _self: _id: [ ];
          } nodes;
        in
        {
          a-resolves = nearest { } (n: n.decls.val or null) result "a";

          b-resolves = nearest { } (n: n.decls.val or null) result "b";
        };

      # ===================================================================
      # 8. DEMAND-DRIVEN EVALUATION (Mokhov 2018, Sloane 2009/2010)
      # ===================================================================

      demandDrivenEval =
        let
          parentGraph = genScope.graph.overlays [
            (genScope.graph.star "company" [
              "eng"
              "sales"
            ])
            (genScope.graph.star "eng" [
              "platform"
              "frontend"
            ])
            (genScope.graph.edge {
              from = "infra";
              to = "platform";
            })
          ];
          nodes = genScope.mkRoots {
            inherit parentGraph;
            decls = {
              company = {
                location = "SF";
                budget = 1000000;
              };
              eng = { };
              sales = {
                budget = 200000;
              };
              platform = {
                size = 8;
              };
              frontend = {
                size = 5;
              };
              infra = {
                size = 3;
              };
            };
          };

          attributes = {
            children = _self: id: lib.filterAttrs (_: n: n.parent == id) nodes.nodes;
            imports = _self: _id: [ ];
            # The boundary-mark floor `resolve` reads at every edge source; `[ ]` states none.
            marks = _self: _id: [ ];
            # Inherited: flows top-down via parent chain (Knuth 1968)
            location = genScope.inherit' { } (n: n.decls.location or null);

            # Synthesized: rolls up bottom-up from children
            headcount =
              self: id:
              let
                node = self.node id;
                local = node.decls.size or 0;
                childIds = builtins.attrNames (self.get id "children");
                childTotal = lib.foldl' (acc: cid: acc + (self.get cid "headcount")) 0 childIds;
              in
              local + childTotal;

            # Parameterized attribute, hand-written: a bare function of self id param, no
            # combinator, no per-parameter cache — a repeated call with the same param recomputes.
            configFor =
              self: id: param:
              let
                node = self.node id;
              in
              node.decls.${param}
                or (if node.parent != null then self.get node.parent "configFor" param else null);
          };

          r = genScope.eval { } attributes nodes;
        in
        {
          # Inherited attribute: location flows from company to all descendants
          infra-location = r.get "infra" "location"; # -> "SF"
          platform-location = r.get "platform" "location"; # -> "SF"

          # Synthesized attribute: headcount aggregates bottom-up
          eng-headcount = r.get "eng" "headcount"; # -> 16 (8+5+3)
          company-headcount = r.get "company" "headcount"; # -> 16

          # Parameterized attribute: lookup by key
          infra-budget = r.get "infra" "configFor" "budget"; # -> 1000000
        };

      # ===================================================================
      # 9. HOAG: DYNAMIC NODE SYNTHESIS (Vogt 1989)
      # ===================================================================

      hoagSynthesis =
        let
          nodes = genScope.mkRoots {
            parentGraph = genScope.graph.nodes [
              "dept:eng"
              "dept:sales"
              "dept:hr"
            ];
            decls = {
              "dept:eng" = {
                budget = 500000;
                headcount = 45;
              };
              "dept:sales" = {
                budget = 200000;
                headcount = 20;
              };
              "dept:hr" = {
                budget = 100000;
                headcount = 8;
              };
            };
            # ── THE KIND VOCABULARY, AND THE ONE EXPANSION IN IT ──
            # A department over the budget threshold expands into an AUDIT. Growth is the spawn
            # channel's: the expansion is declared on the `department` kind, whose `below` set
            # licenses it, and the substrate stamps the audit's kind and parent from the
            # declaration rather than from anything the builder writes.
            kinds = genScope.mkKinds [
              (genScope.mkKind { } "audit")
              (genScope.mkKind {
                below = [ "audit" ];
                spawns.audit.produced = "audit";
                spawns.audit.builder =
                  self: id:
                  lib.optionalAttrs (((self.node id).decls.budget or 0) > 150000) {
                    "audit:${id}" = {
                      id = "audit:${id}";
                      decls = {
                        reviewer = "finance";
                        threshold = 150000;
                      };
                    };
                  };
              } "department")
            ];
            kindById = {
              "dept:eng" = "department";
              "dept:sales" = "department";
              "dept:hr" = "department";
            };
          };

          result = genScope.eval { } {
            # `children` SELECTS among the nodes the scope carries; the audit nodes are GROWN by
            # `spawns.audit` on the `department` kind above.
            children = _self: id: lib.filterAttrs (_: n: n.parent == id) nodes.nodes;
            imports = _self: _id: [ ];
          } nodes;
        in
        {
          # Synthesized nodes exist for departments over threshold
          has-eng-audit = result.allNodes ? "audit:dept:eng"; # true (500k > 150k)
          has-sales-audit = result.allNodes ? "audit:dept:sales"; # true (200k > 150k)
          no-hr-audit = !(result.allNodes ? "audit:dept:hr"); # true (100k < 150k)

          # Synthesized node data
          audit-reviewer = (result.node "audit:dept:eng").decls.reviewer; # "finance"

          # Base nodes protected from overwrite (monotone-add invariant)
          eng-budget = (result.node "dept:eng").decls.budget; # 500000 (unchanged)

          # Typed query finds synthesized nodes
          audit-count = builtins.length (builtins.attrNames (genScope.nodesByKind result "audit")); # 2
        };

      # ===================================================================
      # 10. CIRCULAR ATTRIBUTES (Sloane 2010 §2.2, Magnusson & Hedin)
      # ===================================================================

      circularAttributes =
        let
          nodes = genScope.mkRoots {
            parentGraph = genScope.graph.node "system";
            decls = {
              system = {
                target-accuracy = 95;
              };
            };
          };
          result = genScope.eval { } {
            children = _self: _id: { };
            imports = _self: _id: [ ];
            # The carrier is the integers 0…95 under the arithmetic order: bottom 0, and a height
            # of 95, which is the length of that chain and so an upper bound on the strict
            # ascents any step over it can take. The declaration is about the LATTICE, not about
            # this step — this one converges in eleven — so a step rewritten to approach the
            # target more slowly stays sound against the same declaration.
            accuracy =
              genScope.circular
                {
                  carrier = {
                    bottom = 0;
                    leq = a: b: a <= b;
                    height = 95;
                    # Antisymmetric arithmetic order: not a quotient, and the required fourth
                    # term says so.
                    quotient = false;
                  };
                }
                (
                  self: id: prev:
                  let
                    target = (self.node id).decls.target-accuracy;
                  in
                  if prev >= target then
                    prev
                  else
                    let
                      next = prev + ((target - prev) * 30 / 100 + 1);
                    in
                    if next > target then target else next
                );
          } nodes;
        in
        {
          converged = result.get "system" "accuracy"; # -> 95
        };

      # ===================================================================
      # 11. IMPORT-SCOPED COLLECTION (Neron 2015 §2.4, rule I)
      # ===================================================================

      importCollection =
        let
          nodes = genScope.mkRoots {
            parentGraph = genScope.graph.nodes [
              "app"
              "utils"
              "math"
            ];
            importGraph =
              genScope.graph.overlay
                (genScope.graph.edge {
                  from = "app";
                  to = "utils";
                })
                (
                  genScope.graph.edge {
                    from = "app";
                    to = "math";
                  }
                );
            decls = {
              app = { };
              utils = {
                exports = [
                  "format"
                  "validate"
                ];
              };
              math = {
                exports = [
                  "sum"
                  "avg"
                ];
              };
            };
          };
          result = genScope.eval { } {
            children = _self: id: lib.filterAttrs (_: n: n.parent == id) nodes.nodes;
            imports = _self: id: (_self.node id).decls.__edges.I or [ ];
            marks = _self: _id: [ ];
            available-fns = genScope.collectImports (self: importId: (self.node importId).decls.exports or [ ]);
          } nodes;
        in
        {
          app-fns = result.get "app" "available-fns";
          # -> [ "format" "validate" "sum" "avg" ]
        };

      # ===================================================================
      # 12. RECORD SUBTYPING (`subtypeOf`, van Antwerpen 2018 §2.3)
      # ===================================================================

      structuralSubtyping =
        let
          nodes = genScope.mkRoots {
            parentGraph = genScope.graph.nodes [
              "point2d"
              "point3d"
              "color"
            ];
            decls = {
              point2d = {
                x = "num";
                y = "num";
              };
              point3d = {
                x = "num";
                y = "num";
                z = "num";
              };
              color = {
                r = "num";
                g = "num";
                b = "num";
              };
            };
          };
          result = genScope.eval { } {
            children = _self: id: lib.filterAttrs (_: n: n.parent == id) nodes.nodes;
            imports = _self: _id: [ ];
            marks = _self: _id: [ ];
          } nodes;
          subtype =
            sub: super:
            genScope.subtypeOf {
              # `imports` extends a record; none does here
              wf = genScope.wellFormed {
                alphabet = [ "imports" ];
                expression = "imports*";
              };
              order = genScope.labelOrder {
                alphabet = [ "imports" ];
                layers = [ [ "imports" ] ];
                endOfPath = -1;
              };
              typeSubtype = { sub, super, ... }: sub == super;
            } result { inherit sub super; };
        in
        {
          is-subtype = subtype "point3d" "point2d"; # true
          not-subtype = subtype "point2d" "point3d"; # false
          different = subtype "color" "point3d"; # false
        };

      # ===================================================================
      # 13. CUSTOM EDGE LABELS (van Antwerpen 2018 §2.1)
      # ===================================================================

      customEdgeLabels =
        let
          nodes = genScope.mkRoots {
            parentGraph = genScope.graph.nodes [
              "baseRecord"
              "extRecord"
              "classA"
              "classB"
            ];
            edgeGraphs = [
              # R = record field extension
              {
                label = "R";
                graph = genScope.graph.edge {
                  from = "extRecord";
                  to = "baseRecord";
                };
              }
              # E = class inheritance
              {
                label = "E";
                graph = genScope.graph.edge {
                  from = "classB";
                  to = "classA";
                };
              }
            ];
            decls = {
              baseRecord = {
                z = "num";
              };
              extRecord = {
                x = "num";
                y = "num";
              };
              classA = {
                method-foo = "() -> void";
              };
              classB = {
                method-bar = "() -> int";
              };
            };
          };
          result = genScope.eval { } {
            children = _self: id: lib.filterAttrs (_: n: n.parent == id) nodes.nodes;
            imports = _self: _id: [ ];
            marks = _self: _id: [ ];
            "edges-R" = _self: id: (_self.node id).decls.__edges.R or [ ];
            "edges-E" = _self: id: (_self.node id).decls.__edges.E or [ ];
          } nodes;
        in
        {
          # followEdge: get targets for a custom label
          record-extends = genScope.followEdge "R" result "extRecord";
          # -> [ "baseRecord" ]

          # collectByLabel: gather data from custom-labeled edges
          inherited-methods = genScope.collectByLabel "E" (
            self: id: builtins.attrNames (builtins.removeAttrs (self.node id).decls [ "__edges" ])
          ) result "classB";
          # -> [ "method-foo" ]

          # Edge data from decls.__edges (every declared label is present,
          # empty for labels this node has no edges on)
          all-edges = (result.node "extRecord").decls.__edges;
          # -> { R = [ "baseRecord" ]; E = [ ]; }
        };

      # ===================================================================
      # 14. SCOPED RELATIONS (van Antwerpen 2018 §2.1)
      # ===================================================================

      scopedRelations =
        let
          nodes = genScope.mkRoots {
            parentGraph = genScope.graph.edge {
              from = "inner";
              to = "outer";
            };
            decls = {
              outer = {
                x = 42;
                __typeRel = {
                  x = "Int";
                  y = "String";
                };
                __docRel = {
                  x = "The x coordinate";
                };
              };
              inner = { };
            };
          };
          result = genScope.eval { } {
            children = _self: id: lib.filterAttrs (_: n: n.parent == id) nodes.nodes;
            imports = _self: _id: [ ];
            # The boundary-mark floor `resolve` reads at every edge source; `[ ]` states none.
            marks = _self: _id: [ ];
          } nodes;
        in
        {
          # Value namespace (via decls)
          value-x = nearest { } (n: n.decls.x or null) result "inner"; # -> 42

          # Type namespace (via decls.__typeRel)
          type-x = nearest { } (n: (n.decls.__typeRel or { }).x or null) result "inner"; # -> "Int"

          # Doc namespace
          doc-x = nearest { } (n: (n.decls.__docRel or { }).x or null) result "inner"; # -> "The x coordinate"

          # Direct decl access
          decl-via-node = (result.node "outer").decls.x; # -> 42
        };

      # ===================================================================
      # 15. EVAL DEBUG: CYCLE TRACING (spec Open Question #2/#5)
      # ===================================================================

      evalDebugDemo =
        let
          nodes = genScope.mkRoots {
            parentGraph = genScope.graph.nodes [
              "a"
              "b"
            ];
            importGraph =
              genScope.graph.overlay
                (genScope.graph.edge {
                  from = "a";
                  to = "b";
                })
                (
                  genScope.graph.edge {
                    from = "b";
                    to = "a";
                  }
                );
          };

          # Intentionally cyclic: a.ping reads b.ping, b.ping reads a.ping
          result = genScope.evalDebug { } {
            children = _self: _id: { };
            imports = _self: id: (_self.node id).decls.__edges.I or [ ];
            ping =
              self: id:
              let
                other = builtins.head (self.get id "imports");
              in
              self.get other "ping";
          } nodes;

          # Try to evaluate -- will throw with structured cycle trace
          tried = builtins.tryEval (result.get "a" "ping");
        in
        {
          # The cycle is caught with a structured error, not infinite recursion
          cycle-caught = !tried.success; # -> true
        };

      # ===================================================================
      # 16. GLOBAL COLLECTION AND TYPED QUERIES
      # ===================================================================

      globalCollection =
        let
          nodes = genScope.mkRoots {
            parentGraph = genScope.graph.star "org" [
              "teamA"
              "teamB"
              "teamC"
            ];
            decls = {
              org = { };
              teamA = {
                size = 5;
              };
              teamB = {
                size = 8;
              };
              teamC = {
                size = 3;
              };
            };
            kinds = genScope.mkKinds (
              map (name: genScope.mkKind { } name) [
                "org"
                "team"
              ]
            );
            kindById = {
              org = "org";
              teamA = "team";
              teamB = "team";
              teamC = "team";
            };
          };
          result = genScope.eval { } {
            children = _self: id: lib.filterAttrs (_: n: n.parent == id) nodes.nodes;
            imports = _self: _id: [ ];
          } nodes;
        in
        {
          # collect: iterate all nodes (global -- use sparingly)
          all-sizes = builtins.sort builtins.lessThan (
            genScope.collect { } (self: id: [ ((self.node id).decls.size or 0) ]) result
          ); # -> [ 0 3 5 8 ]

          # collectByKind: filter by type tag
          team-sizes = builtins.sort builtins.lessThan (
            genScope.collectByKind "team" (self: id: [ (self.node id).decls.size ]) result
          ); # -> [ 3 5 8 ]
        };
    };
}
