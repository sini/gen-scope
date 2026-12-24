# A direct child, a sibling and a grandchild. The two poisons distinguish
# demanding a child map from forcing every value in it.
s:
let
  leaf = s.mkKind { } "leaf";
  part = s.mkKind {
    below = [ "leaf" ];
    spawns.detail = {
      produced = "leaf";
      builder = _: id: if id == "c" then { detail.decls.v = 3; } else { };
    };
  } "part";
  host = s.mkKind {
    below = [ "part" ];
    spawns.parts = {
      produced = "part";
      builder =
        _: id:
        if id == "other" then
          throw "cold: unrelated builder"
        else
          {
            c.decls.v = 1;
            d.decls.v = 2;
            bad = throw "cold: unrelated record";
          };
    };
  } "host";
  ev =
    s.eval
      {
        parseParent =
          id:
          builtins.trace ("lookup " + id) (
            if id == "foreign" then
              "other"
            else if id == "detail" then
              "c"
            else
              "r"
          );
      }
      {
        children = _: _: { };
        marks = _: _: [ ];
        edges-x =
          _: id:
          if id == "r" then
            [
              "c"
              "d"
            ]
          else
            [ "r" ];
        edges-y = _: id: if id == "c" then [ "d" ] else [ ];
        edges-z = _: _: [ "other" ];
        score = _: _: 11;
      }
      (
        s.mkRoots {
          parentGraph = s.graph.nodes [
            "r"
            "other"
          ];
          kindById = {
            r = "host";
            other = "host";
          };
          kinds = s.mkKinds [
            leaf
            part
            host
          ];
          decls = {
            r.v = 0;
            other.v = 4;
          };
        }
      );
  walk =
    reader: id: expression:
    map (a: a.value)
      (s.resolve {
        wf = s.wellFormed {
          alphabet = [
            "x"
            "y"
            "z"
          ];
          inherit expression;
        };
        dataFilter = n: n.decls.v;
      } reader id).answers;
  letters =
    expression:
    map (a: a.node)
      (s.resolve {
        wf = s.wellFormed {
          alphabet = [
            "x"
            "y"
            "z"
          ];
          inherit expression;
        };
        dataFilter = _: true;
      } ev "c").answers;
  roots =
    n:
    builtins.foldl' (acc: i: acc + ev.get (if i >= 0 then "r" else "other") "score") 0 (
      builtins.genList (i: i) n
    );
in
{
  single = ev.get "c" "score";
  narrow = letters "x";
  wide = letters "x | y | z";
  parent = ev.get "detail" "score";
  direct = walk ev "r" "x";
  sibling = walk ev "r" "x y";
  multi = walk ev "r" "x | x y";
  overlay = walk (ev // { get = id: a: if a == "edges-x" then [ "d" ] else ev.get id a; }) "c" "x";
  replaced = walk (ev // { node = id: if id == "d" then { decls.v = 5; } else ev.node id; }) "c" "y";
  short = roots 1;
  long = roots 1001;
  bad = ev.get "bad" "marks";
  foreign = ev.get "foreign" "marks";
}
