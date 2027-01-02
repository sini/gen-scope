{
  lib,
  genScope,
  genPreludeLib,
  genGraph,
  ...
}:
let
  H = import ./_helpers.nix { inherit genScope genPreludeLib; };
  inherit (H)
    exactly
    ;

  # ── THE CIRCULAR-NTA FIXTURE ──
  # Shared with `tests/circular-nta.nix`, which holds the same grammar's convergence cells. Both
  # seeded variants are defined there, so the grammar a refusal is earned on and the grammar the
  # clean path converges on are one value rather than two that agree while someone keeps them so.
  circularNta = import ../tests/_fixtures/circular-nta.nix { inherit genScope genGraph; };
  # The spawned-visibility witness, shared with `tests/spawned-visibility.nix`: the refusal below
  # is earned on the same graph whose clean path answers there.
  spawnedVisibility = import ../tests/_fixtures/spawned-visibility.nix { inherit lib genScope; };
in
{
  # ── A CIRCULAR ATTRIBUTE ON AN ON-DEMAND `nta` CHILD ──
  # A shared round's universe is the ENUMERATED node set × the eligible circular names, and an
  # on-demand child is outside the enumeration by construction, so a demand on one is refused by name
  # rather than iterated over a universe that does not hold it. The same attribute converges on the
  # root, which is enumerated (`tests/nta-on-demand.nix`, the clean path).
  config.flake.testsError.nta-on-demand-refusals =
    let
      od = import ../tests/_fixtures/nta-on-demand.nix { inherit genScope; };
    in
    {
      test-a-circular-attribute-on-an-on-demand-child-is-outside-the-rounds-universe = {
        expr = od.ev.get (od.nextOf "r") "counter";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: circular instance 'nta:1:r4:next1:g1:k.counter' is not in the round's universe — its node is outside the evaluated node set the universe is derived from";
        };
      };
      # `ntaOnDemand` is a set, so a repeat is refused by name rather than dropped.
      test-a-family-named-twice-on-demand-is-refused-by-name = {
        expr = genScope.mkKind {
          nta.sub = od.sub;
          ntaOnDemand = [
            "sub"
            "sub"
          ];
        } "twice";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.mkKind: nta: kind 'twice' declares [\"sub\"] more than once in `ntaOnDemand`. `ntaOnDemand` is the set of the kind's NTAs whose children are never enumerated, so a family is in it or not; name each once.";
        };
      };
    };

  # ── THE SAME TWO REFUSALS, EARNED OVER A SPAWNED SUBTREE ──
  # The cells above run the combinator on a bare integer and settle what each message SAYS. These
  # run the same two failures inside the composed grammar — a lattice indexed by nodes that did not
  # exist when the attribute was declared — and settle that composing the carriers does not blunt
  # either refusal. `tests/circular-nta.nix` holds the same grammar's clean path, without which a
  # pair of refusals is equally consistent with a grammar that refuses whatever it is given.
  #
  # ★ WHAT THE MESSAGE NAMES, STATED BECAUSE IT IS THE DIAGNOSTIC COST OF THE PRODUCT CARRIER. Both
  # texts name 'c' — the node the circular attribute is homed at — and neither names the member
  # whose contribution broke the ascent or exhausted the chain. That follows from where the SCC is
  # carried: one attribute instance over a product lattice is ONE circular attribute as far as the
  # combinator is concerned, so the coordinate it can report is the instance's. An author reads
  # which member moved by diffing the two states, not out of the refusal.
  config.flake.testsError.circular-nta-refusals = {
    # The neighbours' contribution replacing a member's own seed rather than joining it. The
    # iteration index is the first round in which any member had a non-empty neighbour, which is
    # the first round in which a replacement could drop anything.
    test-a-non-monotone-contribution-over-the-spawned-subtree-names-monotonicity = {
      expr = circularNta.nonMonotone;
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: circular attribute on 'c' took a step its declared order does not ascend, at iteration 1 — the step is not monotone on the declared carrier, so the iteration is not a Kleene ascent and no least fixed point is being computed";
      };
    };

    # A height one short of the cycle's length. The step count the message reports is the one this
    # run actually took, so a cell asserting the text asserts that the bound came off the
    # declaration rather than being recited from it.
    test-a-height-one-short-of-the-cycle-refutes-the-declaration = {
      expr = circularNta.shortHeight;
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: circular attribute on 'c' is still ascending after 3 steps, so the declared height of 2 is exceeded — the bound is derived from the declaration, and what this refutes is the declaration rather than an iteration budget";
      };
    };
  };

  # ── THE SPAWNED KEY'S CONTRACT, TWO COLLISION FLAVORS ──
  # A spawn builder's return is keyed by the child it names, and that key was checked against
  # neither the scope's own registered nodes nor a sibling spawn's own output — either one silently
  # discards whichever record materializes second. Both cells build their own fixture by hand
  # (rather than through `domain-carrier-refusals`' `runWith`) because that helper's scope carries
  # exactly one registered vertex, and a registered-id collision needs a second one to collide with.
  config.flake.testsError.spawn-key-collision-refusals = {
    # flavor (B): the spawned key equals an ALREADY-REGISTERED node's id.
    test-a-spawned-key-colliding-with-a-registered-node-is-refused-by-name = {
      expr =
        builtins.deepSeq
          (genScope.eval { }
            {
              children = _self: _id: { };
            }
            (
              genScope.mkRoots {
                parentGraph = genScope.graph.overlay (genScope.graph.node "a") (genScope.graph.node "b");
                kindById.a = "host";
                kindById.b = "leaf";
                decls.a = { };
                decls.b = { };
                kinds = genScope.mkKinds [
                  (genScope.mkKind { } "leaf")
                  (genScope.mkKind {
                    below = [ "leaf" ];
                    spawns.leaf.produced = "leaf";
                    spawns.leaf.builder = _self: id: {
                      b = {
                        id = "b";
                        parent = id;
                        decls = { };
                      };
                    };
                  } "host")
                ];
              }
            )
          ).allNodes
          null;
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: kind 'host' spawns 'leaf' and its builder returned a child 'b', which is already a registered node's id. A spawned key mints an identity nothing declared; colliding with a key the scope already carries discards whichever record materializes second, silently. Choose a key no registered node already carries.";
      };
    };

    # flavor (C): two of a host's OWN spawns produce the same key.
    test-a-spawned-key-colliding-with-a-sibling-spawn-is-refused-by-name = {
      expr =
        builtins.deepSeq
          (genScope.eval { }
            {
              children = _self: _id: { };
            }
            (
              genScope.mkRoots {
                parentGraph = genScope.graph.node "a";
                kindById.a = "host";
                decls.a = { };
                kinds = genScope.mkKinds [
                  (genScope.mkKind { } "leafOne")
                  (genScope.mkKind { } "leafTwo")
                  (genScope.mkKind {
                    below = [
                      "leafOne"
                      "leafTwo"
                    ];
                    spawns.leafOne.produced = "leafOne";
                    spawns.leafOne.builder = _self: id: {
                      shared = {
                        id = "shared";
                        parent = id;
                        decls = { };
                      };
                    };
                    spawns.leafTwo.produced = "leafTwo";
                    spawns.leafTwo.builder = _self: id: {
                      shared = {
                        id = "shared";
                        parent = id;
                        decls = { };
                      };
                    };
                  } "host")
                ];
              }
            )
          ).allNodes
          null;
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: kind 'host' spawns 'leafTwo' and its builder returned a child 'shared', which an earlier spawn on this same host already produced. Two spawns sharing a key on one host silently overwrite one another. Choose a key none of this host's own spawns already produced.";
      };
    };

    # A child whose `id` disagrees with its key: the key is the identity, so the second copy is
    # refused naming the kind, the key and the offending id (it used to recurse without bound).
    test-a-spawned-child-whose-id-disagrees-with-its-key-is-refused-by-name = {
      expr =
        builtins.deepSeq
          (genScope.eval { }
            {
              children = _self: _id: { };
            }
            (
              genScope.mkRoots {
                parentGraph = genScope.graph.node "a";
                kindById.a = "host";
                decls.a = { };
                kinds = genScope.mkKinds [
                  (genScope.mkKind { } "leaf")
                  (genScope.mkKind {
                    below = [ "leaf" ];
                    spawns.leaf.produced = "leaf";
                    spawns.leaf.builder = _self: id: {
                      warp = {
                        id = "weft";
                        parent = id;
                        decls = { };
                      };
                    };
                  } "host")
                ];
              }
            )
          ).allNodes
          null;
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: kind 'host' spawns 'leaf' and its builder returned a child 'warp' whose `id` is 'weft' rather than its key 'warp'. A spawned child's identity is the key its builder returned it under: the substrate settles collisions on that key and stamps `id` from it, so a builder asserting a different id is naming a node the key set never registered. Drop the field.";
      };
    };
  };

  # ── THE DEBUG EVALUATOR'S COMPOSED-READ REFUSAL ──
  # The composed child-record read forces a node acquisition at the id whose children are asked
  # for — on the spawn channel, `(ev.node id).kind` decides which builders run — and the debug
  # evaluator can satisfy that for a non-root id only through `parseParent`. Without it the read
  # refuses BY NAME. The message is asserted, not merely that something threw: several other
  # throws are reachable from the same fixture (the kindless `unknown attribute` among them), and
  # a `tryEval` cell would be equally satisfied by any of them. The clean arm — the same read with
  # `parseParent` supplied — answers in `tests/spawned-visibility.nix`, so the pair varies exactly
  # one formal.
  config.flake.testsError.spawned-visibility-refusals = {
    test-walk-on-spawned-quotient-edge-keeps-the-raw-refusal = {
      expr = import ../retained-circular.nix genScope true;
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: self.get 'edges-x' on 'c' demands a raw value of a quotient-converged instance — its carrier declares `quotient = true`, so what converged is a class representative under the declared order and not a fixed point of the step. Read it with `getRepresentative`, which returns it tagged.";
      };
    };

    test-only-demanding-the-unrelated-record-forces-it = {
      expr = (import ../retained-reader.nix genScope).bad;
      expectedError = {
        type = "ThrownError";
        msg = exactly "cold: unrelated record";
      };
    };
    test-only-demanding-the-unrelated-builder-forces-it = {
      expr = (import ../retained-reader.nix genScope).foreign;
      expectedError = {
        type = "ThrownError";
        msg = exactly "cold: unrelated builder";
      };
    };

    test-debug-composed-read-without-parseParent-refuses-by-name = {
      expr = genScope.childrenIds spawnedVisibility.debugNoParse "winnow";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: evalDebug requires parseParent for non-root nodes";
      };
    };

    # ── THE MIS-POINTED PARENT, WHICH MESSAGE EACH ARM CARRIES ──
    # The boolean pair — that BOTH arms refuse catchably, where one used to diverge into an
    # uncatchable `stack overflow` — is `tests/spawned-visibility.nix`. Two throws are reachable
    # from the mis-pointed fixtures and they name different causes a caller must act differently
    # on, so a `tryEval` cell is equally satisfied by either and only these pin which fired.
    test-a-parent-that-does-not-carry-the-child-is-refused-by-name = {
      expr = spawnedVisibility.misPointedToChildless.node "winnow";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: node 'winnow' not reachable (parent: husk)";
      };
    };
    test-a-parent-that-does-not-resolve-is-refused-by-name = {
      expr = spawnedVisibility.misPointedToUnresolvable.node "winnow";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: node 'winnow' not reachable (parent: nosuch) — 'nosuch' does not resolve either: its `parseParent` chain reaches no root. A parent naming a node the scope cannot ground is the same user error as a parent that does not carry the child, and it is refused the same way.";
      };
    };

    # ── EVALDEBUG MEMBERSHIP REFUSALS (NONEXISTENT / GHOST / MISSING NTA) ──
    test-evalDebug-no-spawn-missing-get-refuses-by-name = {
      expr =
        let
          ev =
            genScope.evalDebug { }
              {
                children = _: _: { };
                imports = _: _: [ ];
                probe = _: _: 3;
              }
              {
                nodes.h = {
                  id = "h";
                  parent = null;
                  decls = { };
                };
                nodeOrder = [ "h" ];
              };
        in
        ev.get "missing" "probe";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: node 'missing' not reachable from roots";
      };
    };
    test-evalDebug-no-spawn-missing-getTraced-value-refuses-by-name = {
      expr =
        let
          ev =
            genScope.evalDebug { }
              {
                children = _: _: { };
                imports = _: _: [ ];
                probe = _: _: 3;
              }
              {
                nodes.h = {
                  id = "h";
                  parent = null;
                  decls = { };
                };
                nodeOrder = [ "h" ];
              };
        in
        (ev.getTraced "missing" "probe").value;
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: node 'missing' not reachable from roots";
      };
    };
    test-evalDebug-no-spawn-missing-getRepresentative-refuses-by-name = {
      expr =
        let
          ev =
            genScope.evalDebug { }
              {
                children = _: _: { };
                imports = _: _: [ ];
                quot =
                  genScope.circular
                    {
                      carrier = {
                        bottom = 0;
                        leq = a: b: a <= b;
                        height = 2;
                        quotient = true;
                      };
                    }
                    (
                      _: _: prev:
                      prev
                    );
              }
              {
                nodes.h = {
                  id = "h";
                  parent = null;
                  decls = { };
                };
                nodeOrder = [ "h" ];
              };
        in
        ev.getRepresentative "missing" "quot";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: node 'missing' not reachable from roots";
      };
    };
    test-evalDebug-spawn-no-parseParent-missing-get-refuses-by-name = {
      expr = spawnedVisibility.debugNoParse.get "missing" "imports";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: node 'missing' not reachable from roots";
      };
    };
    test-evalDebug-spawn-null-parseParent-missing-get-refuses-by-name = {
      expr =
        let
          ev =
            genScope.evalDebug
              {
                parseParent = _: null;
              }
              {
                children = _: _: { };
                imports = _: _: [ ];
                probe = _: _: 3;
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
                      builder = _: _: { };
                    };
                  } "host")
                ];
              };
        in
        ev.get "missing" "probe";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: node 'missing' not reachable from roots";
      };
    };
    test-evalDebug-spawn-ghost-under-existing-parent-refuses-by-name = {
      expr = spawnedVisibility.debugWithParse.get "ghost" "imports";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: node 'ghost' not reachable (parent: millstone)";
      };
    };
    test-evalDebug-spawn-cyclic-parseParent-refuses-by-name = {
      expr =
        let
          ev =
            genScope.evalDebug
              {
                parseParent = nid: nid;
              }
              {
                children = _: _: { };
                imports = _: _: [ ];
                probe = _: _: 3;
              }
              {
                nodes.h = {
                  id = "h";
                  parent = null;
                  decls = { };
                };
                nodeOrder = [ "h" ];
              };
        in
        ev.get "ghost" "probe";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: node 'ghost' not reachable (parent: ghost) — 'ghost' does not resolve either: its `parseParent` chain reaches no root. A parent naming a node the scope cannot ground is the same user error as a parent that does not carry the child, and it is refused the same way.";
      };
    };
    test-evalDebug-missing-nta-key-get-refuses-by-name = {
      expr =
        let
          kinds = genScope.mkKinds [
            (genScope.mkKind {
              nta.sub = _: _: {
                g.a.decls = { };
              };
            } "host")
          ];
          ev =
            genScope.evalDebug { }
              {
                children = _: _: { };
                imports = _: _: [ ];
                v = _: _: 3;
              }
              {
                nodes.r = {
                  id = "r";
                  kind = "host";
                  parent = null;
                  decls = { };
                };
                nodeOrder = [ "r" ];
                inherit kinds;
              };
          missingId = genScope.mintNtaId {
            host = "r";
            name = "sub";
            group = "g";
            key = "missing";
          };
        in
        ev.get missingId "v";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.nta: node '${
          genScope.mintNtaId {
            host = "r";
            name = "sub";
            group = "g";
            key = "missing";
          }
        }' not reachable: NTA 'sub' on host 'r' yields group 'g' with no key 'missing'";
      };
    };
    test-evalDebug-missing-nta-name-get-refuses-by-name = {
      expr =
        let
          kinds = genScope.mkKinds [
            (genScope.mkKind {
              nta.sub = _: _: {
                g.a.decls = { };
              };
            } "host")
          ];
          ev =
            genScope.evalDebug { }
              {
                children = _: _: { };
                imports = _: _: [ ];
                v = _: _: 3;
              }
              {
                nodes.r = {
                  id = "r";
                  kind = "host";
                  parent = null;
                  decls = { };
                };
                nodeOrder = [ "r" ];
                inherit kinds;
              };
          missingId = genScope.mintNtaId {
            host = "r";
            name = "noname";
            group = "g";
            key = "a";
          };
        in
        ev.get missingId "v";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: node '${
          genScope.mintNtaId {
            host = "r";
            name = "noname";
            group = "g";
            key = "a";
          }
        }' not reachable from roots";
      };
    };
    # F3: a true cycle through a spawned child's `self.node` preserves the closing read in the trace.
    test-evalDebug-true-cycle-through-spawned-child-node-keeps-closing-read-from-host = {
      expr =
        let
          ev =
            genScope.evalDebug
              {
                parseParent = id: if id == "h/k" then "h" else null;
              }
              {
                imports = _: _: [ ];
                label = self: id: builtins.seq (self.node id) "lab";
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
        ev.get "h" "children";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: cycle detected: h.children -> h/k.label -> h.children";
      };
    };
    test-evalDebug-true-cycle-through-spawned-child-node-keeps-closing-read-from-child = {
      expr =
        let
          ev =
            genScope.evalDebug
              {
                parseParent = id: if id == "h/k" then "h" else null;
              }
              {
                imports = _: _: [ ];
                label = self: id: builtins.seq (self.node id) "lab";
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
        ev.get "h/k" "label";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: cycle detected: h/k.label -> h.children -> h/k.label";
      };
    };

    # F5: true cycles closing through a grown child (NTA key-set cycles, lazy-list NTA cycles,
    # spawn-builder self-cycles, and looping parseParent/NTA host cycles) end in named catchable
    # cycle throws matching main's traces rather than uncatchable infinite recursion or stack overflow.
    test-evalDebug-nta-cycle-from-child-names-main-trace = {
      expr =
        let
          nLab = genScope.mintNtaId {
            host = "r";
            name = "fam";
            group = "first";
            key = "lab";
          };
          ev =
            genScope.evalDebug { }
              {
                imports = _: _: [ ];
                children = _: _: { };
                defs = _: _: [ { a = 1; } ];
                label = self: id: builtins.seq (self.node id) "lab";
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
                          first.${self.get nLab "label"} = [
                            {
                              attr = "defs";
                              def = 0;
                              at = [ "a" ];
                            }
                          ];
                        };
                  } "fam")
                ];
              };
        in
        ev.get nLab "label";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: cycle detected: nta:1:r3:fam5:first3:lab.label -> r.nta-children -> nta:1:r3:fam5:first3:lab.label";
      };
    };
    test-evalDebug-nta-cycle-from-root-names-main-trace = {
      expr =
        let
          nLab = genScope.mintNtaId {
            host = "r";
            name = "fam";
            group = "first";
            key = "lab";
          };
          ev =
            genScope.evalDebug { }
              {
                imports = _: _: [ ];
                children = _: _: { };
                defs = _: _: [ { a = 1; } ];
                label = self: id: builtins.seq (self.node id) "lab";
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
                          first.${self.get nLab "label"} = [
                            {
                              attr = "defs";
                              def = 0;
                              at = [ "a" ];
                            }
                          ];
                        };
                  } "fam")
                ];
              };
        in
        builtins.attrNames (ev.get "r" "nta-children").fam.first;
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: cycle detected: r.nta-children -> nta:1:r3:fam5:first3:lab.label -> r.nta-children";
      };
    };
    test-evalDebug-nta-cycle-from-node-names-main-trace = {
      expr =
        let
          nLab = genScope.mintNtaId {
            host = "r";
            name = "fam";
            group = "first";
            key = "lab";
          };
          ev =
            genScope.evalDebug { }
              {
                imports = _: _: [ ];
                children = _: _: { };
                defs = _: _: [ { a = 1; } ];
                label = self: id: builtins.seq (self.node id) "lab";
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
                          first.${self.get nLab "label"} = [
                            {
                              attr = "defs";
                              def = 0;
                              at = [ "a" ];
                            }
                          ];
                        };
                  } "fam")
                ];
              };
        in
        (ev.node nLab).id;
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: cycle detected: r.nta-children -> nta:1:r3:fam5:first3:lab.label -> r.nta-children";
      };
    };
    test-evalDebug-nta-two-attr-cycle-from-child-names-main-trace = {
      expr =
        let
          nA = genScope.mintNtaId {
            host = "r";
            name = "fam";
            group = "first";
            key = "a";
          };
          ev =
            genScope.evalDebug { }
              {
                imports = _: _: [ ];
                children = _: _: { };
                defs = _: _: [ { a = 1; } ];
                size = self: _: builtins.attrNames (self.get "r" "nta-children").fam.first;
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
                          first =
                            if self.get nA "size" == [ ] then
                              { }
                            else
                              {
                                a = [
                                  {
                                    attr = "defs";
                                    def = 0;
                                    at = [ "a" ];
                                  }
                                ];
                              };
                        };
                  } "fam")
                ];
              };
        in
        ev.get nA "size";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: cycle detected: nta:1:r3:fam5:first1:a.size -> r.nta-children -> nta:1:r3:fam5:first1:a.size";
      };
    };
    test-evalDebug-nta-two-attr-cycle-from-root-names-main-trace = {
      expr =
        let
          nA = genScope.mintNtaId {
            host = "r";
            name = "fam";
            group = "first";
            key = "a";
          };
          ev =
            genScope.evalDebug { }
              {
                imports = _: _: [ ];
                children = _: _: { };
                defs = _: _: [ { a = 1; } ];
                size = self: _: builtins.attrNames (self.get "r" "nta-children").fam.first;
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
                          first =
                            if self.get nA "size" == [ ] then
                              { }
                            else
                              {
                                a = [
                                  {
                                    attr = "defs";
                                    def = 0;
                                    at = [ "a" ];
                                  }
                                ];
                              };
                        };
                  } "fam")
                ];
              };
        in
        builtins.attrNames (ev.get "r" "nta-children").fam.first;
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: cycle detected: r.nta-children -> nta:1:r3:fam5:first1:a.size -> r.nta-children";
      };
    };
    test-evalDebug-spawn-builder-self-cycle-names-main-trace = {
      expr =
        let
          ev =
            genScope.evalDebug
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
        ev.get "h/k" "v";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: cycle detected: h/k.v -> h.derived-children -> h.derived-children";
      };
    };
    test-evalDebug-nta-lazy-list-cycle-from-child-names-main-trace = {
      expr =
        let
          nLab = genScope.mintNtaId {
            host = "r";
            name = "fam";
            group = "first";
            key = "lab";
          };
          ev =
            genScope.evalDebug { }
              {
                imports = _: _: [ ];
                children = _: _: { };
                defs = _: _: [ { a = 1; } ];
                label = self: id: [ (builtins.seq (self.node id) "lab") ];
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
                          first.${builtins.head (self.get nLab "label")} = [
                            {
                              attr = "defs";
                              def = 0;
                              at = [ "a" ];
                            }
                          ];
                        };
                  } "fam")
                ];
              };
        in
        builtins.deepSeq (ev.get nLab "label") true;
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: cycle detected: nta:1:r3:fam5:first3:lab.label -> r.nta-children -> nta:1:r3:fam5:first3:lab.label";
      };
    };
    test-evalDebug-nta-lazy-list-cycle-from-root-names-main-trace = {
      expr =
        let
          nLab = genScope.mintNtaId {
            host = "r";
            name = "fam";
            group = "first";
            key = "lab";
          };
          ev =
            genScope.evalDebug { }
              {
                imports = _: _: [ ];
                children = _: _: { };
                defs = _: _: [ { a = 1; } ];
                label = self: id: [ (builtins.seq (self.node id) "lab") ];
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
                          first.${builtins.head (self.get nLab "label")} = [
                            {
                              attr = "defs";
                              def = 0;
                              at = [ "a" ];
                            }
                          ];
                        };
                  } "fam")
                ];
              };
        in
        builtins.attrNames (ev.get "r" "nta-children").fam.first;
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: cycle detected: r.nta-children -> nta:1:r3:fam5:first3:lab.label -> r.nta-children";
      };
    };
    test-evalDebug-looping-parseParent-nta-node-names-cycle = {
      expr =
        let
          nSub = genScope.mintNtaId {
            host = "x";
            name = "sub";
            group = "g";
            key = "a";
          };
          ev =
            genScope.evalDebug
              {
                parseParent = id: if id == "x" then nSub else null;
              }
              {
                imports = _: _: [ ];
                children = _: _: { };
                probe = _: _: 3;
              }
              {
                nodes.r = {
                  id = "r";
                  kind = "host";
                  parent = null;
                  decls = { };
                };
                nodeOrder = [ "r" ];
                kinds = genScope.mkKinds [
                  (genScope.mkKind { } "leaf")
                  (genScope.mkKind {
                    below = [ "leaf" ];
                    spawns.l = {
                      produced = "leaf";
                      builder = _: _id: {
                        "x".decls = { };
                      };
                    };
                    nta.sub = _: id: if id == "r" then { g.a.decls = { }; } else { };
                  } "host")
                ];
              };
        in
        ev.node "x";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: cycle detected: nta:1:x3:sub1:g1:a -> nta:1:x3:sub1:g1:a";
      };
    };

    # F7: a missing id requested inside a host's NTA builder is refused by name on the check stack
    # rather than silently served (red before `r2-edit`).
    test-evalDebug-ghost-id-read-inside-nta-builder-refuses-by-name = {
      expr =
        let
          ad = at: {
            attr = "defs";
            def = 0;
            inherit at;
          };
          ev =
            genScope.evalDebug { }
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
                          second.${self.get "nobody" "label"} = [ (ad [ "b" ]) ];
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
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: node 'nobody' not reachable from roots";
      };
    };
    test-evalDebug-missing-nta-key-read-inside-nta-builder-refuses-by-name = {
      expr =
        let
          ad = at: {
            attr = "defs";
            def = 0;
            inherit at;
          };
          missing = genScope.mintNtaId {
            host = "r";
            name = "fam";
            group = "first";
            key = "zz";
          };
          ev =
            genScope.evalDebug { }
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
                          second.${self.get missing "label"} = [ (ad [ "b" ]) ];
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
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.nta: node '${
          genScope.mintNtaId {
            host = "r";
            name = "fam";
            group = "first";
            key = "zz";
          }
        }' not reachable: NTA 'fam' on host 'r' yields group 'first' with no key 'zz'";
      };
    };
  };
}
