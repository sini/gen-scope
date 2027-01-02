# A NODE'S EDGE INDEX AND ITS DECLARATIONS ARE TWO CHANNELS (den-hoag-7nqvq).
# `mkRoots` publishes the labelled edge index `{ <label> = [ target … ]; }` on each root record's
# field `labelledEdges`, beside `parent`, and returns `decls` exactly as the caller wrote it. The index used
# to be injected into `decls` under a reserved key, where a right-biased `//` replaced a caller's
# own key of that name without a word. The message halves of the refusals below are cells in
# `ci/tests-error/edges-channel.nix`.
{ genScope, ... }:
let
  S = genScope;
  edge = from: to: S.graph.edge { inherit from to; };
  # The value as a cell reads it: forced whole, and a caught throw read as the token `REFUSED`.
  dig =
    v:
    let
      t = builtins.tryEval (builtins.deepSeq v v);
    in
    if t.success then t.value else "REFUSED";

  # `subtypeOf`'s options for the P5 cells: fields are a node's own declarations (no label carries
  # one), and a field's type is a word compared by equality.
  p5Options = {
    wf = S.wellFormed {
      alphabet = [ "R" ];
      expression = "R*";
    };
    order = S.labelOrder {
      alphabet = [ "R" ];
      layers = [ [ "R" ] ];
      endOfPath = -1;
    };
    typeSubtype = { sub, super, ... }: sub == super;
  };

  # a —uses→ t2, a —uses→ t1 (declared in that order), a —also→ t1 (two labels sharing a target),
  # a —I→ lib1. `a`'s own declarations hold a caller key `__edges` as data. `z` is unrelated: its
  # declaration value throws, and in `evZ` its `children` throws, an error no read of `a` demands.
  roots = S.mkRoots {
    importGraph = edge "a" "lib1";
    edgeGraphs = [
      {
        label = "uses";
        graph = S.graph.overlays [
          (edge "a" "t2")
          (edge "a" "t1")
        ];
      }
      {
        label = "also";
        graph = edge "a" "t1";
      }
    ];
    decls = {
      a = {
        k = 1;
        __edges = "caller data";
      };
      z = {
        bad = throw "z-boom-decl";
      };
      t1 = { };
      t2 = { };
    };
  };
  # A boundary mark on `a` withholds `also` from ordinary resolution.
  attrs = zThrows: {
    children = _self: id: if zThrows && id == "z" then throw "z-boom-children" else { };
    imports = self: id: (self.node id).labelledEdges.I or [ ];
    edges-uses = self: id: (self.node id).labelledEdges.uses or [ ];
    edges-also = self: id: (self.node id).labelledEdges.also or [ ];
    marks =
      _self: id:
      if id == "a" then
        [
          {
            name = "boundary";
            admits = l: l != "also";
          }
        ]
      else
        [ ];
  };
  ev = S.eval { } (attrs false) roots;
  evZ = S.eval { } (attrs true) roots;
  wf1 =
    l:
    S.wellFormed {
      alphabet = [ l ];
      expression = S.wfl.lit l;
    };
  resolveAt =
    l:
    S.resolve {
      wf = wf1 l;
      dataFilter = _: true;
    } ev "a";

  # A host whose spawn builder reads the host's edge index through the handle and spawns one child
  # per `uses` target; `forge` makes the builder return the edge field on each child as well.
  spawnScope =
    forge:
    S.mkRoots {
      kinds = S.mkKinds [
        (S.mkKind { } "leaf")
        (S.mkKind {
          below = [ "leaf" ];
          spawns.leaves = {
            produced = "leaf";
            builder =
              handle: id:
              builtins.listToAttrs (
                map (t: {
                  name = "leaf:${t}@${id}";
                  value = {
                    decls.of = t;
                  }
                  // (if forge then { labelledEdges.forged = [ "x" ]; } else { });
                }) ((handle.node id).labelledEdges.uses or [ ])
              );
          };
        } "host")
        (S.mkKind { } "target")
      ];
      parentGraph = S.graph.node "h";
      edgeGraphs = [
        {
          label = "uses";
          graph = S.graph.overlays [
            (edge "h" "t2")
            (edge "h" "t1")
          ];
        }
      ];
      kindById = {
        h = "host";
        t1 = "target";
        t2 = "target";
      };
    };
  spawnEv =
    forge:
    S.eval { } {
      children = _: _: { };
      marks = _: _: [ ];
    } (spawnScope forge);

  # A non-set declaration on `n`, beside a well-formed `m`.
  nonSet = S.mkRoots {
    decls = {
      n = 5;
      m = {
        ok = true;
      };
    };
  };
in
{
  flake.tests.edges-channel = {
    # ── G1: the caller's declarations come back exactly as written ──
    test-G1-a-callers-own-edges-key-is-returned-unchanged = {
      expr =
        (S.mkRoots {
          decls.n = {
            __edges = "mine";
            k = 1;
          };
        }).nodes.n.decls;
      expected = {
        __edges = "mine";
        k = 1;
      };
    };

    # ── G2: the raw index is complete, and the declarations stay the caller's ──
    # Both labels sharing `t1` stay apart, and the declared order `t2, t1` is kept.
    test-G2-the-raw-index-keeps-every-label-and-the-declared-order = {
      expr = dig (ev.node "a").labelledEdges;
      expected = {
        I = [ "lib1" ];
        also = [ "t1" ];
        uses = [
          "t2"
          "t1"
        ];
      };
    };
    test-G2-the-declarations-beside-the-index-are-the-callers = {
      expr = dig (ev.node "a").decls;
      expected = {
        __edges = "caller data";
        k = 1;
      };
    };
    # The record's published fields: the index rides beside `parent`, never inside `decls`.
    test-G2-a-root-record-publishes-edges-beside-parent = {
      expr = builtins.attrNames roots.nodes.a;
      expected = [
        "decls"
        "id"
        "kind"
        "labelledEdges"
        "parent"
      ];
    };

    # ── G3: visibility is untouched (equal to main) ──
    test-G3-a-marked-letter-is-withheld-from-followEdge = {
      expr = dig (S.followEdge "also" ev "a");
      expected = [ ];
    };
    test-G3-the-withheld-edge-is-reported-as-authored = {
      expr = dig ((resolveAt "also").withheld "a");
      expected = [
        {
          label = "also";
          marks = [ "boundary" ];
          target = "t1";
        }
      ];
    };
    test-G3-an-unmarked-letter-is-followed-in-declared-order = {
      expr = dig (S.followEdge "uses" ev "a");
      expected = [
        "t2"
        "t1"
      ];
    };

    # ── G4: reading one node's index demands nothing of an unrelated node ──
    test-G4-the-raw-index-never-reaches-an-unrelated-error = {
      expr = dig (evZ.node "a").labelledEdges;
      expected = {
        I = [ "lib1" ];
        also = [ "t1" ];
        uses = [
          "t2"
          "t1"
        ];
      };
    };
    test-G4-followEdge-never-reaches-an-unrelated-error = {
      expr = dig (S.followEdge "uses" evZ "a");
      expected = [
        "t2"
        "t1"
      ];
    };
    # The live control that `z`'s error is real: the whole-graph relation forces it.
    test-G4-control-the-whole-graph-relation-reaches-it = {
      expr = dig (evZ.structuralEdges "a");
      expected = "REFUSED";
    };

    # ── G6: the spawn handle serves the host's index; a builder cannot forge one ──
    test-G6-a-builder-reads-its-hosts-index-through-the-handle = {
      expr = dig (spawnEv false).allNodeIds;
      expected = [
        "h"
        "leaf:t1@h"
        "leaf:t2@h"
        "t2"
        "t1"
      ];
    };
    test-G6-a-builder-returning-the-edge-field-is-refused = {
      expr = dig (spawnEv true).allNodeIds;
      expected = "REFUSED";
    };
    # A spawned child carries no `labelledEdges` field: it declares no edge graph.
    test-G6-a-spawned-child-carries-no-edge-field = {
      expr = (spawnEv false).node "leaf:t1@h" ? labelledEdges;
      expected = false;
    };

    # ── P5: `subtypeOf` compares the caller's declarations as written, and nothing else ──
    # Record subtyping reads each record's fields off `decls` (van Antwerpen 2018 §2.3, Fig. 4). The edge
    # index is not among them, and a caller key spelled `__edges` is a field like any other: while the
    # index rode in `decls` under that key, the reader had to strip it, and stripping it dropped the
    # caller's own field.
    test-P5-equal-declarations-with-different-edge-indexes-are-subtypes = {
      expr =
        let
          r = S.mkRoots {
            parentGraph = S.graph.nodes [
              "n1"
              "n2"
              "t"
            ];
            edgeGraphs = [
              {
                label = "uses";
                graph = edge "n1" "t";
              }
            ];
            decls = {
              n1.k = "int";
              n2.k = "int";
            };
          };
          ev = S.eval { } {
            children = _: _: { };
            imports = _: _: [ ];
            edges-R = _: _: [ ];
            marks = _: _: [ ];
          } r;
        in
        {
          indexesDiffer = (ev.node "n1").labelledEdges != (ev.node "n2").labelledEdges;
          oneWay = S.subtypeOf p5Options ev {
            sub = "n1";
            super = "n2";
          };
          otherWay = S.subtypeOf p5Options ev {
            sub = "n2";
            super = "n1";
          };
        };
      expected = {
        indexesDiffer = true;
        oneWay = true;
        otherWay = true;
      };
    };
    test-P5-a-callers-edges-key-is-a-field = {
      expr =
        let
          r = S.mkRoots {
            parentGraph = S.graph.nodes [
              "i"
              "s"
              "none"
            ];
            decls = {
              i = {
                k = "int";
                __edges = "int";
              };
              s = {
                k = "int";
                __edges = "str";
              };
              none.k = "int";
            };
          };
          ev = S.eval { } {
            children = _: _: { };
            imports = _: _: [ ];
            edges-R = _: _: [ ];
            marks = _: _: [ ];
          } r;
          sub = sub: super: S.subtypeOf p5Options ev { inherit sub super; };
        in
        {
          differentType = sub "i" "s";
          differentTypeBack = sub "s" "i";
          missingField = sub "none" "i";
          extraField = sub "i" "none";
        };
      expected = {
        differentType = false;
        differentTypeBack = false;
        missingField = false;
        extraField = true;
      };
    };

    # A caller's `fields` hook is handed the same `decls`, so it sees a caller key spelled `__edges`. The hook
    # here turns that key's presence into a field: a record without it is no subtype of one with it.
    test-P5-a-fields-hook-receives-the-callers-edges-key = {
      expr =
        let
          r = S.mkRoots {
            parentGraph = S.graph.nodes [
              "with"
              "without"
            ];
            decls = {
              "with" = {
                k = "int";
                __edges = "caller data";
              };
              without.k = "int";
            };
          };
          ev = S.eval { } {
            children = _: _: { };
            imports = _: _: [ ];
            edges-R = _: _: [ ];
            marks = _: _: [ ];
          } r;
          options = p5Options // {
            fields = d: {
              inherit (d) k;
              hasEdgesKey = if d ? __edges then "yes" else "no";
            };
          };
          sub = sub: super: S.subtypeOf options ev { inherit sub super; };
        in
        {
          withoutUnderWith = sub "without" "with";
          withUnderWith = sub "with" "with";
        };
      expected = {
        withoutUnderWith = false;
        withUnderWith = true;
      };
    };

    # ── G7: a non-set declaration is refused, catchably, where it is read ──
    test-G7-a-non-set-decls-read-is-refused-catchably = {
      expr = (builtins.tryEval nonSet.nodes.n.decls).success;
      expected = false;
    };
    # Demand-local: the malformed entry fires only where its own node's `decls` is read.
    test-G7-a-sibling-reads-its-own-decls = {
      expr = nonSet.nodes.m.decls;
      expected = {
        ok = true;
      };
    };
    test-G7-the-malformed-nodes-other-fields-are-served = {
      expr = {
        inherit (nonSet.nodes.n) id parent labelledEdges;
      };
      expected = {
        id = "n";
        parent = null;
        labelledEdges = { };
      };
    };

    # Key-only emptiness check at `mkRoots`: a `type`-labelled edge graph whose edges are unread
    # must stay lazy (matching its ordinary neighbour `tape`) even when a kind carries `kindValue`.
    test-unread-type-labelled-edge-graph-is-not-forced-at-mkRoots = {
      expr =
        let
          kindVal = {
            kind = "host";
            __mint.minted = "host:a";
            __sealed = { };
          };
          kinds = S.mkKinds [ (S.mkKind { kindValue = kindVal; } "host") ];
          probe =
            lbl:
            let
              r = S.mkRoots {
                inherit kinds;
                parentGraph = S.graph.node "h";
                edgeGraphs = [
                  {
                    label = lbl;
                    graph = S.graph.node "h" // {
                      edges = throw "edge-index-${lbl}-poison";
                    };
                  }
                ];
                decls.h = {
                  ok = true;
                };
                kindById.h = "host";
              };
            in
            {
              decls = r.nodes.h.decls;
              readingEdgeStillFails =
                !(builtins.tryEval (builtins.deepSeq r.nodes.h.labelledEdges.${lbl} true)).success;
            };
        in
        {
          typeLabel = probe "type";
          tapeLabel = probe "tape";
        };
      expected = {
        typeLabel = {
          decls = {
            ok = true;
          };
          readingEdgeStillFails = true;
        };
        tapeLabel = {
          decls = {
            ok = true;
          };
          readingEdgeStillFails = true;
        };
      };
    };
  };
}
