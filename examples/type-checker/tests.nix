# Type checker tests.
{
  genScope,
  lib,
  result,
}:
let
  # The nearest declaration is the field, a record extension before a superclass.
  subtype =
    sub: super:
    genScope.subtypeOf {
      wf = genScope.wellFormed {
        alphabet = [
          "R"
          "E"
        ];
        expression = "(R | E)*";
      };
      order = genScope.labelOrder {
        alphabet = [
          "R"
          "E"
        ];
        layers = [
          [ "R" ]
          [ "E" ]
        ];
        endOfPath = -1;
      };
      typeSubtype = { sub, super, ... }: sub == super;
    } result { inherit sub super; };
in
{
  # --- Record subtyping (van Antwerpen 2018 §2.3, Fig. 4 <:-Rec) ----

  point3d-subtype-of-point2d = subtype "Point3D" "Point2D"; # true
  point2d-not-subtype-of-point3d = subtype "Point2D" "Point3D"; # false
  color-not-subtype-of-point2d = subtype "Color" "Point2D"; # false
  # `x` and `y` come through the R edge
  named-point-subtype-of-point2d = subtype "NamedPoint" "Point2D"; # true
  # ... and through the E edge
  circle-subtype-of-shape = subtype "Circle" "Shape"; # true

  # --- Record extension via R edges (van Antwerpen 2018 Fig. 4) --

  named-point-fields =
    let
      fields = result.get "NamedPoint" "fields";
    in
    builtins.sort builtins.lessThan (builtins.attrNames fields);

  named-point-field-count = result.get "NamedPoint" "fieldCount";

  named-point-name-type =
    let
      fields = result.get "NamedPoint" "fields";
    in
    fields.name;

  # --- Class inheritance via E edges (Neron 2015 §3, Fig. 16) ----

  circle-fields =
    let
      fields = result.get "Circle" "fields";
    in
    builtins.sort builtins.lessThan (builtins.attrNames fields);

  rect-fields =
    let
      fields = result.get "Rect" "fields";
    in
    builtins.sort builtins.lessThan (builtins.attrNames fields);

  shape-fields = builtins.attrNames (result.get "Shape" "fields");

  circle-has-shape-fields =
    let
      shapeFields = result.get "Shape" "fields";
      circleFields = result.get "Circle" "fields";
    in
    builtins.all (k: circleFields ? ${k}) (builtins.attrNames shapeFields);

  # --- Scoped relations: type vs value namespaces -----------------

  type-lookup-num = result.get "root" "typeKind" "Num";
  type-lookup-circle = result.get "root" "typeKind" "Circle";
  type-lookup-unknown = result.get "root" "typeKind" "Nonexistent";
  env-bindings = (result.node "env").decls.__bindings;

  # --- HOAG synthesis: generic instantiation (Vogt 1989) ----------

  pair-exists = result.allNodes ? "Pair<Num,String>";
  pair-fields = (result.node "Pair<Num,String>").decls;
  pair-type = (result.node "Pair<Num,String>").kind;

  all-records = builtins.sort builtins.lessThan (
    builtins.attrNames (genScope.nodesByKind result "record")
  );

  # --- Custom edge labels ----------------------------------------

  r-edges = genScope.followEdge "R" result "NamedPoint";
  e-edges = genScope.followEdge "E" result "Circle";
  no-e-on-record = genScope.followEdge "E" result "Point2D";

  # --- Ambiguity --------------------------------------------------

  # More than one DISTINCT declaring node among the resolutions (Neron §2.2).
  name-not-ambiguous =
    builtins.length (
      lib.unique (
        map (a: a.node)
          (genScope.resolve {
            inherit (genScope.neron) wf;
            mode = "witnesses";
            dataFilter = n: n.decls.name or null;
          } result "NamedPoint").answers
      )
    ) > 1;
}
