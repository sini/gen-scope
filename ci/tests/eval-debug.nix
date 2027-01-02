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

    # F1: a real spawned child is served by `get` / `getTraced` even when `parseParent` is absent
    # or returns null (matching `eval`), while composed reads without `parseParent` still refuse.
    test-unplaced-spawned-child-served-without-parseParent-or-null-parseParent = {
      expr =
        let
          kinds = genScope.mkKinds [
            (genScope.mkKind { } "leaf")
            (genScope.mkKind {
              below = [ "leaf" ];
              spawns.kids = {
                produced = "leaf";
                builder = _: hid: {
                  "h/k" = {
                    id = "h/k";
                    parent = hid;
                    decls.v = 7;
                  };
                };
              };
            } "host")
          ];
          s = {
            nodes.h = {
              id = "h";
              kind = "host";
              parent = null;
              decls = { };
            };
            nodeOrder = [ "h" ];
            inherit kinds;
          };
          attrs = {
            children = _: _: { };
            imports = _: _: [ ];
            probe = _: _: 3;
            rootReads = self: _: self.get "h/k" "probe";
          };
          dNone = evalDebug { } attrs s;
          dNull = evalDebug { parseParent = _: null; } attrs s;
        in
        {
          none = dNone.get "h/k" "probe";
          nullParse = dNull.get "h/k" "probe";
          inBody = dNone.getTraced "h" "rootReads";
        };
      expected = {
        none = 3;
        nullParse = 3;
        inBody = {
          trace = [ "h.rootReads" ];
          value = 3;
        };
      };
    };

    # F2: membership verification runs outside `evalDebug`'s shadow stack and without the composed
    # `children` channel, so neither a cross-family NTA key read nor a `children` body reading a
    # constant attribute of its own spawned child reports a false cycle.
    test-no-false-cycle-on-cross-family-nta-and-children-reading-spawned-child = {
      expr =
        let
          ntaId =
            key: group:
            genScope.mintNtaId {
              host = "r";
              name = "fam";
              inherit group key;
            };
          ad = at: {
            attr = "defs";
            def = 0;
            inherit at;
          };
          mkFam =
            lab:
            evalDebug { }
              {
                imports = _: _: [ ];
                children = _: _: { };
                defs = _: _: [
                  {
                    a = 1;
                    b = 2;
                  }
                ];
                label = lab;
                probe = _: _: 3;
              }
              {
                nodes.r = {
                  id = "r";
                  kind = "fam";
                  parent = null;
                  decls = { };
                };
                nodeOrder = [ "r" ];
                kinds = genScope.mkKinds [
                  (genScope.mkKind {
                    nta.fam =
                      self: id:
                      if id != "r" then
                        { }
                      else
                        {
                          first.seed = [ (ad [ "a" ]) ];
                          second.${self.get (ntaId "seed" "first") "label"} = [ (ad [ "b" ]) ];
                        };
                  } "fam")
                ];
              };
          dFamConst = mkFam (_: _: "lab");
          dFamId = mkFam (_: id: if (genScope.decodeNta id).key == "seed" then "lab" else "z");
          dFamNode = mkFam (self: id: builtins.seq (self.node id) "lab");
          dCh =
            evalDebug
              {
                parseParent = id: if id == "h/k" then "h" else null;
              }
              {
                imports = _: _: [ ];
                label = _: _: "lab";
                probe = _: _: 3;
                children =
                  self: id: if id == "h" && self.get "h/k" "label" == "lab" then { h2 = self.node "h2"; } else { };
              }
              {
                nodes = {
                  h = {
                    id = "h";
                    kind = "host";
                    parent = null;
                    decls = { };
                  };
                  h2 = {
                    id = "h2";
                    kind = "leaf";
                    parent = "h";
                    decls = { };
                  };
                };
                nodeOrder = [
                  "h"
                  "h2"
                ];
                kinds = genScope.mkKinds [
                  (genScope.mkKind { } "leaf")
                  (genScope.mkKind {
                    below = [ "leaf" ];
                    spawns.kids = {
                      produced = "leaf";
                      builder = _: id: {
                        "h/k" = {
                          id = "h/k";
                          parent = id;
                          decls.v = 7;
                        };
                      };
                    };
                  } "host")
                ];
              };
        in
        {
          famConst = dFamConst.get (ntaId "lab" "second") "probe";
          famId = dFamId.get (ntaId "lab" "second") "probe";
          famNode = dFamNode.get (ntaId "lab" "second") "probe";
          chIds = builtins.attrNames (dCh.get "h" "children");
          chKid = dCh.get "h/k" "probe";
        };
      expected = {
        famConst = 3;
        famId = 3;
        famNode = 3;
        chIds = [ "h2" ];
        chKid = 3;
      };
    };

    # F4: a placed `get` on a spawned child does not force the host's `children` attribute and
    # works in a grammar that declares no `children` attribute at all.
    test-unread-or-absent-host-children-not-forced-on-placed-get = {
      expr =
        let
          kinds = genScope.mkKinds [
            (genScope.mkKind { } "leaf")
            (genScope.mkKind {
              below = [ "leaf" ];
              spawns.kids = {
                produced = "leaf";
                builder = _: id: {
                  "h/k" = {
                    id = "h/k";
                    parent = id;
                    decls.v = 7;
                  };
                };
              };
            } "host")
          ];
          s = {
            nodes.h = {
              id = "h";
              kind = "host";
              parent = null;
              decls = { };
            };
            nodeOrder = [ "h" ];
            inherit kinds;
          };
          opts = {
            parseParent = id: if id == "h/k" then "h" else null;
          };
          dThrow = evalDebug opts {
            imports = _: _: [ ];
            children = _: id: if id == "h" then throw "children-of-h" else { };
            probe = _: _: 3;
          } s;
          dNoChild = evalDebug opts {
            imports = _: _: [ ];
            probe = _: _: 3;
          } s;
        in
        {
          throwingChildren = dThrow.get "h/k" "probe";
          absentChildren = dNoChild.get "h/k" "probe";
        };
      expected = {
        throwingChildren = 3;
        absentChildren = 3;
      };
    };

    # F5: true cycles closing through a grown child (NTA key-set cycle, lazy-list NTA cycle,
    # and spawn-builder self-cycle) end in catchable named cycle throws rather than uncatchable
    # Nix `infinite recursion encountered`.
    test-true-cycles-through-grown-children-are-catchable = {
      expr =
        let
          ntaLab = genScope.mintNtaId {
            host = "r";
            name = "fam";
            group = "first";
            key = "lab";
          };
          ad = {
            attr = "defs";
            def = 0;
            at = [ "a" ];
          };
          mkNtaCyc =
            labelFn: keyOf:
            evalDebug { }
              {
                imports = _: _: [ ];
                children = _: _: { };
                defs = _: _: [ { a = 1; } ];
                label = labelFn;
              }
              {
                nodes.r = {
                  id = "r";
                  kind = "fam";
                  parent = null;
                  decls = { };
                };
                nodeOrder = [ "r" ];
                kinds = genScope.mkKinds [
                  (genScope.mkKind {
                    nta.fam =
                      self: id: if id != "r" then { } else { first.${keyOf (self.get ntaLab "label")} = [ ad ]; };
                  } "fam")
                ];
              };
          dNta = mkNtaCyc (self: id: builtins.seq (self.node id) "lab") (x: x);
          dLazyList = mkNtaCyc (self: id: [ (builtins.seq (self.node id) "lab") ]) builtins.head;
          dSpawn =
            evalDebug
              {
                parseParent = id: if builtins.match "h/.*" id != null then "h" else null;
              }
              {
                imports = _: _: [ ];
                children = _: _: { };
                v = self: id: (self.node id).decls.v;
              }
              {
                nodes.h = {
                  id = "h";
                  kind = "host";
                  parent = null;
                  decls = { };
                };
                nodeOrder = [ "h" ];
                kinds = genScope.mkKinds [
                  (genScope.mkKind { } "leaf")
                  (genScope.mkKind {
                    below = [ "leaf" ];
                    spawns.kids = {
                      produced = "leaf";
                      builder = h: _id: {
                        ${(h.node "h/k").decls.n} = {
                          decls.v = 1;
                        };
                        "h/k".decls.n = "h/z";
                      };
                    };
                  } "host")
                ];
              };
        in
        {
          nta = (builtins.tryEval (dNta.get ntaLab "label")).success;
          lazyList = (builtins.tryEval (dLazyList.get ntaLab "label")).success;
          spawn = (builtins.tryEval (dSpawn.get "h/k" "v")).success;
        };
      expected = {
        nta = false;
        lazyList = false;
        spawn = false;
      };
    };

    # F6: an NTA group whose key is read via `self.getNta` from a sibling group is answered
    # without a false cycle on the check stack (red before `r2-edit`).
    test-nta-group-key-via-getNta-reports-no-false-cycle = {
      expr =
        let
          ad = at: {
            attr = "defs";
            def = 0;
            inherit at;
          };
          ev =
            evalDebug { }
              {
                imports = _: _: [ ];
                children = _: _: { };
                defs = _: _: [
                  {
                    a = 1;
                    b = 2;
                  }
                ];
                label = _: _: "lab";
                probe = _: _: 3;
              }
              {
                nodes.r = {
                  id = "r";
                  kind = "fam";
                  parent = null;
                  decls = { };
                };
                nodeOrder = [ "r" ];
                kinds = genScope.mkKinds [
                  (genScope.mkKind {
                    nta.fam =
                      self: id:
                      if id != "r" then
                        { }
                      else
                        {
                          first.seed = [ (ad [ "a" ]) ];
                          second.${self.getNta "fam" "first" "seed" "label"} = [ (ad [ "b" ]) ];
                        };
                  } "fam")
                ];
              };
        in
        ev.get (genScope.mintNtaId {
          host = "r";
          name = "fam";
          group = "second";
          key = "lab";
        }) "probe";
      expected = 3;
    };

    # F6: an NTA group whose keys come from reading `(self.get host "nta-children").fam.first`
    # is answered without a false cycle on the check stack (red before `r2-edit`).
    test-nta-group-key-via-nta-children-channel-reports-no-false-cycle = {
      expr =
        let
          ad = at: {
            attr = "defs";
            def = 0;
            inherit at;
          };
          ev =
            evalDebug { }
              {
                imports = _: _: [ ];
                children = _: _: { };
                defs = _: _: [
                  {
                    a = 1;
                    b = 2;
                  }
                ];
                probe = _: _: 3;
              }
              {
                nodes.r = {
                  id = "r";
                  kind = "fam";
                  parent = null;
                  decls = { };
                };
                nodeOrder = [ "r" ];
                kinds = genScope.mkKinds [
                  (genScope.mkKind {
                    nta.fam =
                      self: id:
                      if id != "r" then
                        { }
                      else
                        {
                          first.seed = [ (ad [ "a" ]) ];
                          second = builtins.mapAttrs (_: _: [ (ad [ "b" ]) ]) (self.get "r" "nta-children").fam.first;
                        };
                  } "fam")
                ];
              };
        in
        ev.get (genScope.mintNtaId {
          host = "r";
          name = "fam";
          group = "second";
          key = "seed";
        }) "probe";
      expected = 3;
    };
  };
}
