{ lib, genScope, ... }:
let
  inherit (genScope) evalDebug;

  # Simple case: no cycles
  scope = genScope.mkRoots {
    parentGraph = genScope.graph.node "a";
    importGraph = genScope.graph.empty;
    decls = {
      a = {
        val = 42;
      };
    };
    kindById = { };
  };

  debugResult =
    evalDebug
      {
        parseParent = _: null;
      }
      {
        children = self: id: { };
        imports = self: id: [ ];
        value = self: id: (self.node id).decls.val or 0;
      }
      scope;

  # Cycle case: a.x depends on a.y depends on a.x
  cycleRoots = genScope.mkRoots {
    parentGraph = genScope.graph.node "a";
    importGraph = genScope.graph.empty;
    decls = {
      a = { };
    };
    kindById = { };
  };

  cycleResult =
    evalDebug
      {
        parseParent = _: null;
      }
      {
        children = self: id: { };
        imports = self: id: [ ];
        x = self: id: self.get id "y";
        y = self: id: self.get id "x";
      }
      cycleRoots;

  # Indirect cycle: a.p → b.q → a.p
  indirectRoots = genScope.mkRoots {
    parentGraph = genScope.graph.nodes [
      "a"
      "b"
    ];
    importGraph = genScope.graph.empty;
    decls = {
      a = { };
      b = { };
    };
    kindById = { };
  };

  indirectResult =
    evalDebug
      {
        parseParent = _: null;
      }
      {
        children = self: id: { };
        imports = self: id: [ ];
        p = self: id: self.get "b" "q";
        q = self: id: self.get "a" "p";
      }
      indirectRoots;
in
{
  flake.tests."eval-debug" = {
    test-no-cycle-works = {
      expr = debugResult.get "a" "value";
      expected = 42;
    };

    test-direct-cycle-throws = {
      expr = builtins.tryEval (cycleResult.get "a" "x");
      expected = {
        success = false;
        value = false;
      };
    };

    test-indirect-cycle-throws = {
      expr = builtins.tryEval (indirectResult.get "a" "p");
      expected = {
        success = false;
        value = false;
      };
    };

    test-unknown-attr-throws = {
      expr = builtins.tryEval (debugResult.get "a" "nope");
      expected = {
        success = false;
        value = false;
      };
    };

    test-node-resolution = {
      expr = (debugResult.node "a").id;
      expected = "a";
    };

    # evalDebug materializes nothing, so the ordered enumeration refuses BY NAME alongside
    # `allNodes`. Without the entry a caller would meet an `attribute missing` error that
    # tryEval cannot catch and that names neither the record nor the reason.
    test-allNodeIds-refuses = {
      expr = builtins.tryEval debugResult.allNodeIds;
      expected = {
        success = false;
        value = false;
      };
    };
  };

  # THE TRACE AS A RETURNED VALUE. The read recording used to exist only as text inside a
  # cycle throw; it is now a value the caller receives, readable WITHOUT forcing the value it
  # accompanies. That is what makes the dynamic recording comparable against the static
  # structural derivation at all — while it lived in a throw message there was nothing to
  # compare.
  flake.tests."eval-debug-trace" = {
    test-accessor-trace-starts-empty = {
      expr = debugResult.trace;
      expected = [ ];
    };
    test-traced-read-answers-value-and-path = {
      expr = debugResult.getTraced "a" "value";
      expected = {
        value = 42;
        trace = [ "a.value" ];
      };
    };
    # The path is available even where the value is not — the case the throw message used to
    # be the only carrier for.
    test-cycle-trace-is-readable-without-forcing-the-value = {
      expr = (cycleResult.getTraced "a" "x").trace;
      expected = [ "a.x" ];
    };
    test-cycle-value-still-throws = {
      expr = builtins.tryEval (cycleResult.getTraced "a" "x").value;
      expected = {
        success = false;
        value = false;
      };
    };
    test-unknown-attribute-trace-is-readable = {
      expr = (debugResult.getTraced "a" "nope").trace;
      expected = [ "a.nope" ];
    };
    # The path deepens through the reads an attribute makes: `p` on `a` reads `q` on `b`,
    # which reads `p` on `a` again — the indirect cycle, recorded in order.
    test-nested-reads-extend-the-path = {
      expr =
        let
          r = builtins.tryEval (indirectResult.getTraced "a" "p").value;
        in
        [
          (indirectResult.getTraced "a" "p").trace
          r.success
        ];
      expected = [
        [ "a.p" ]
        false
      ];
    };
    # `get` is `getTraced` without the path, so the two cannot drift apart.
    test-get-agrees-with-traced-read = {
      expr = debugResult.get "a" "value" == (debugResult.getTraced "a" "value").value;
      expected = true;
    };

    # Membership verification sits inside `value`, so `.trace` remains readable without forcing.
    test-missing-node-trace-is-readable-without-forcing-value = {
      expr = (debugResult.getTraced "missing" "value").trace;
      expected = [ "missing.value" ];
    };

    # Membership verification touches only the addressed node (and its placed parent chain),
    # never unrelated roots or sibling children.
    test-root-read-does-not-force-unrelated-root-or-child = {
      expr =
        let
          s = {
            nodes = {
              h = {
                id = "h";
                parent = null;
                decls.v = 42;
              };
              poisonRoot = {
                id = "poisonRoot";
                parent = null;
                decls = throw "unrelated-root";
              };
            };
            nodeOrder = [
              "h"
              "poisonRoot"
            ];
          };
          ev = evalDebug { } {
            children = _: id: if id == "poisonRoot" then throw "unrelated-child" else { };
            imports = _: _: [ ];
            probe = _: _: 3;
          } s;
        in
        ev.get "h" "probe";
      expected = 3;
    };

    test-placed-spawned-read-does-not-force-unrelated-root-or-sibling = {
      expr =
        let
          kinds = genScope.mkKinds [
            (genScope.mkKind { } "leaf")
            (genScope.mkKind {
              below = [ "leaf" ];
              spawns.kids = {
                produced = "leaf";
                builder =
                  _: hid:
                  if hid == "h" then
                    {
                      "h/k" = {
                        id = "h/k";
                        parent = hid;
                        decls.v = 7;
                      };
                      "h/poison" = {
                        id = "h/poison";
                        parent = hid;
                        decls = throw "unrelated-sibling";
                      };
                    }
                  else
                    throw "unrelated-root-spawn";
              };
            } "host")
          ];
          s = {
            nodes = {
              h = {
                id = "h";
                kind = "host";
                parent = null;
                decls = { };
              };
              other = {
                id = "other";
                kind = "host";
                parent = null;
                decls = throw "unrelated-root";
              };
            };
            nodeOrder = [
              "h"
              "other"
            ];
            inherit kinds;
          };
          ev =
            evalDebug
              {
                parseParent = nid: if builtins.substring 0 2 nid == "h/" then "h" else null;
              }
              {
                children = _: _: { };
                imports = _: _: [ ];
                probe = _: _: 3;
              }
              s;
        in
        [
          (ev.get "h/k" "probe")
          (genScope.childrenIds ev "h/k")
        ];
      expected = [
        3
        [ ]
      ];
    };

    test-valid-nta-by-id-and-getHostAt-still-serve = {
      expr =
        let
          kinds = genScope.mkKinds [
            (genScope.mkKind {
              nta.sub = _: _: {
                g.a.decls.x = 1;
              };
            } "host")
          ];
          s = {
            nodes.r = {
              id = "r";
              kind = "host";
              parent = null;
              decls = { };
            };
            nodeOrder = [ "r" ];
            inherit kinds;
          };
          ev = evalDebug { } {
            children = _: _: { };
            imports = _: _: [ ];
            v = _: _: 3;
            hostMap = _: _: { sub.g.a = 99; };
            fromHost = self: _: self.getHostAt "hostMap";
            viaGetNta = self: _: self.getNta "sub" "g" "a" "v";
          } s;
          childId = genScope.mintNtaId {
            host = "r";
            name = "sub";
            group = "g";
            key = "a";
          };
        in
        [
          (ev.get childId "v")
          (ev.get childId "fromHost")
          (ev.get "r" "viaGetNta")
        ];
      expected = [
        3
        99
        3
      ];
    };
  };
}
