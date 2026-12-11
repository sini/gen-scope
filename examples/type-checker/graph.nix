# Structural type system scope graph (van Antwerpen 2018 §2.3).
#
# Record types are modeled as scopes. Field declarations are the scope's decls.
# Record extension uses R (record) edges. Class inheritance uses E edges.
# Structural subtyping: A <: B iff every field in B exists in A.
#
# Type language:
#   Num, Bool, String                     -- primitives
#   { x: Num, y: Num }                    -- record type (scope)
#   { z: Num } extends { x: Num, y: Num } -- record extension (R edge)
#   (Num, Num) -> Bool                    -- function type
#
# Program:
#   type Point2D = { x: Num, y: Num }
#   type Point3D = { x: Num, y: Num, z: Num }
#   type Color   = { r: Num, g: Num, b: Num }
#   type Named   = { name: String }
#   type NamedPoint = Named extends Point2D
#   type Pair<A,B> = { fst: A, snd: B }       (generic, HOAG-synthesized)
#
#   class Shape  { area: () -> Num }
#   class Circle extends Shape { radius: Num }
#   class Rect   extends Shape { width: Num, height: Num }
{ genScope, lib }:
let
  # ── THE KIND VOCABULARY, AND THE ONE EXPANSION IN IT ──
  # `root` expands into a RECORD — the instantiated generic — and says so at registration, where
  # `record` must already rank below it. A generic instantiated at firing time could otherwise
  # produce any kind at all, including its own host's, and nothing would be able to say whether the
  # expansion terminates.
  kinds = genScope.mkKinds [
    (genScope.mkKind { } "primitive")
    (genScope.mkKind { } "record")
    (genScope.mkKind { } "class")
    (genScope.mkKind { } "env")
    (genScope.mkKind {
      below = [ "record" ];
      spawns.record.produced = "record";
      spawns.record.builder = _self: _id: {
        "Pair<Num,String>" = {
          id = "Pair<Num,String>";
          parent = "root";
          decls = {
            fst = "Num";
            snd = "String";
          };
        };
      };
    } "root")
  ];

  roots = genScope.mkRoots {
    parentGraph = genScope.graph.star "root" [
      "Point2D"
      "Point3D"
      "Color"
      "Named"
      "NamedPoint"
      "Shape"
      "Circle"
      "Rect"
      "env"
    ];
    edgeGraphs = [
      # R = record field extension (van Antwerpen 2018 Fig. 4, 5)
      {
        label = "R";
        graph = genScope.graph.edge {
          from = "NamedPoint";
          to = "Point2D";
        };
      }
      # E = class inheritance (Neron 2015 §3, Fig. 16)
      {
        label = "E";
        graph = genScope.graph.overlays [
          (genScope.graph.edge {
            from = "Circle";
            to = "Shape";
          })
          (genScope.graph.edge {
            from = "Rect";
            to = "Shape";
          })
        ];
      }
    ];
    decls = {
      root = {
        __typeDecl = {
          "Point2D" = "record";
          "Point3D" = "record";
          Color = "record";
          Named = "record";
          NamedPoint = "record";
          Shape = "class";
          Circle = "class";
          Rect = "class";
          Num = "primitive";
          Bool = "primitive";
          String = "primitive";
        };
      };
      "Point2D" = {
        x = "Num";
        y = "Num";
      };
      "Point3D" = {
        x = "Num";
        y = "Num";
        z = "Num";
      };
      Color = {
        r = "Num";
        g = "Num";
        b = "Num";
      };
      Named = {
        name = "String";
      };
      NamedPoint = {
        name = "String";
      };
      Shape = {
        area = "() -> Num";
      };
      Circle = {
        radius = "Num";
      };
      Rect = {
        width = "Num";
        height = "Num";
      };
      env = {
        __bindings = {
          origin = "Point2D";
          p3 = "Point3D";
          distance = "(Point2D, Point2D) -> Num";
        };
      };
    };
    kinds = kinds;
    kindById = {
      root = "root";
      "Point2D" = "record";
      "Point3D" = "record";
      Color = "record";
      Named = "record";
      NamedPoint = "record";
      Shape = "class";
      Circle = "class";
      Rect = "class";
      env = "env";
    };
  };

  # `children` SELECTS among the nodes the scope carries — nothing here makes a node. The
  # Pair record is GROWN by `spawns.record` on the `root` kind, where its descent is settled
  # at registration.
  mkAttributes =
    roots: userAttrs:
    let
      baseAttrs = {
        children = _self: id: lib.filterAttrs (_: n: n.parent == id) roots.nodes;
        imports = _self: _id: [ ];
        "edges-R" = _self: id: (_self.node id).decls.__edges.R or [ ];
        "edges-E" = _self: id: (_self.node id).decls.__edges.E or [ ];
        # The boundary-mark floor every resolution reads; `[ ]` states none.
        marks = _: _: [ ];
      };
    in
    baseAttrs // userAttrs;
in
{
  inherit roots mkAttributes;
}
