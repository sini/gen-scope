{
  genScope,
  genPreludeLib,
  ...
}:
let
  H = import ./_helpers.nix { inherit genScope genPreludeLib; };
  inherit (H)
    circular
    mkKind
    mkKinds
    exactly
    ;
in
{
  # ── THE `nta` CHANNEL'S REFUSALS ──
  # Every refusal of the recursive NTA form carries the `nta:` token, so a reader tells its rule
  # apart from `spawns`' by the token and never by the builder's shape. The fixture is shared with
  # `tests/nta.nix`, whose value cells are the clean path over the same graph.
  config.flake.testsError.nta-refusals =
    let
      fx = import ../tests/_fixtures/nta.nix { inherit genScope; };
      inherit (genScope) mintNtaId;
      k = mkKind { } "t";
      loop =
        circular
          {
            carrier = {
              bottom = 0;
              leq = a: b: a <= b;
              height = 1;
              quotient = false;
            };
          }
          (
            _: _: _:
            { }
          );
      forced = v: builtins.deepSeq v v;
      seedRefusal = seed: forced (map (e: e.value) (fx.seedOfChild (fx.seeded seed)));
      at = "gen-scope.nta: kind 'raw' NTA 'x' on host 'r'";
      el = "${at}, child 'g'/'k', seed element 0";
      c = fx.child;
      err = msg: {
        type = "ThrownError";
        msg = exactly msg;
      };
    in
    {
      # ── item 1 · the declaration ladder, in order ──
      test-an-nta-that-is-not-an-attribute-set-is-refused = {
        expr = mkKind {
          nta = 3;
        } "t";
        expectedError = err "gen-scope.mkKind: nta: kind 't' declares an `nta` that is a int rather than an attribute set of builders keyed by NTA name";
      };
      # The circular arm precedes the applicability arm: a circular declaration is not `callable`,
      # so under `spawns`' order this message could never fire.
      test-a-circular-nta-builder-is-refused-as-circular = {
        expr = mkKind {
          nta.c = loop;
        } "t";
        expectedError = err "gen-scope.mkKind: nta: kind 't' declares NTA(s) [\"c\"] whose builder is a circular declaration. An `nta` builder computes the NODE SET, and a node set that is a fixed point of its own iterate is the per-step growth the spawn-read restriction refuses. A child's ATTRIBUTES may be circular; its EXISTENCE may not. Declare the builder as a plain function.";
      };
      test-an-nta-builder-that-cannot-be-applied-is-refused = {
        expr = mkKind {
          nta.c = 3;
        } "t";
        expectedError = err "gen-scope.mkKind: nta: kind 't' declares NTA(s) [\"c\"] whose builder cannot be applied";
      };

      # ── `notAKind`'s four arms ──
      test-registry-a-record-with-no-nta-field-is-refused = {
        expr = mkKinds [ (builtins.removeAttrs k [ "nta" ]) ];
        expectedError = err ''gen-scope.mkKinds: not every entry is a kind declaration: ["entry 0 nta: carries no `nta` field"]'';
      };
      test-registry-an-nta-that-is-not-an-attribute-set-is-refused = {
        expr = mkKinds [ (k // { nta = 3; }) ];
        expectedError = err ''gen-scope.mkKinds: not every entry is a kind declaration: ["entry 0 nta: carries an `nta` that is not an attribute set"]'';
      };
      test-registry-a-circular-nta-builder-is-refused = {
        expr = mkKinds [ (k // { nta.c = loop; }) ];
        expectedError = err ''gen-scope.mkKinds: not every entry is a kind declaration: ["entry 0 nta: carries an `nta` builder that is a circular declaration"]'';
      };
      test-registry-an-nta-builder-that-cannot-be-applied-is-refused = {
        expr = mkKinds [ (k // { nta.c = 3; }) ];
        expectedError = err ''gen-scope.mkKinds: not every entry is a kind declaration: ["entry 0 nta: carries an `nta` builder that cannot be applied"]'';
      };

      # ── item 2 · the seed is a list of addresses (U1-l, U1-m, P-f) ──
      test-U1l-a-constant-seed-is-refused = {
        expr = seedRefusal { x = 7; };
        expectedError = err "${at}, child 'g'/'k': a seed is a list of addresses into the host's evaluated definitions, and this builder returned a set. A builder points into its host's definitions and never supplies its child's definitions as a value, which is what makes a constant seed inexpressible.";
      };
      test-U1l-a-value-inside-the-list-is-not-an-address = {
        expr = seedRefusal [ { x = 7; } ];
        expectedError = err "${el}: a seed element is not an address { attr : string; def : int >= 0; at : [ name | index >= 0 ]; }";
      };
      test-U1l-an-ill-typed-address-is-not-an-address = {
        expr = seedRefusal [
          {
            attr = "defs";
            def = "0";
            at = [ "s" ];
          }
        ];
        expectedError = err "${el}: a seed element is not an address { attr : string; def : int >= 0; at : [ name | index >= 0 ]; }";
      };
      test-U1m-an-empty-path-is-refused = {
        expr = seedRefusal [ (fx.addr 0 [ ]) ];
        expectedError = err "${el}: an address with an empty path re-addresses a whole definition, which is not a strict sub-value of it. Name at least one step inside the definition.";
      };
      test-U1l-an-absent-path-does-not-resolve = {
        expr = seedRefusal [ (fx.addr 0 [ "absent" ]) ];
        expectedError = err "${el}: address does not resolve: the path [\"absent\"] is absent from definition 0 of 'defs'";
      };
      test-Pf-an-attribute-the-evaluation-does-not-declare-does-not-resolve = {
        expr = seedRefusal [
          {
            attr = "nosuch";
            def = 0;
            at = [ "s" ];
          }
        ];
        expectedError = err "${el}: address does not resolve: the evaluation declares no attribute 'nosuch' to carry the host's definitions";
      };
      test-an-attribute-that-is-not-a-list-does-not-resolve = {
        expr = seedRefusal [
          {
            attr = "notAList";
            def = 0;
            at = [ "s" ];
          }
        ];
        expectedError = err "${el}: address does not resolve: 'notAList' on the host is a set, not a list of definitions";
      };
      test-a-definition-out-of-range-does-not-resolve = {
        expr = seedRefusal [ (fx.addr 5 [ "s" ]) ];
        expectedError = err "${el}: address does not resolve: 'defs' on the host holds 1 definition(s), and the address names definition 5";
      };

      # ── item 3 · the firing-time shapes and the registered collision (U1-j) ──
      test-a-builder-output-that-is-not-an-attribute-set-is-refused = {
        expr = builtins.attrNames ((fx.rawRun (_: _: [ ])).get "r" "nta-children").x;
        expectedError = err "${at}: the builder returned a list rather than an attribute set of groups { <group> = { <key> = <seed>; }; }";
      };
      test-a-group-that-is-not-an-attribute-set-is-refused = {
        expr = builtins.attrNames ((fx.rawRun (_: _: { g = [ ]; })).get "r" "nta-children").x.g;
        expectedError = err "${at}: the builder's group 'g' is a list rather than an attribute set of seeds keyed by child key";
      };
      test-U1j-a-minted-id-a-registered-node-carries-is-refused = {
        expr =
          (fx.rawNodes (_: _: { g.k = [ (fx.addr 0 [ "s" ]) ]; }) {
            ${c} = {
              id = c;
              kind = "raw";
              parent = null;
              decls = { };
            };
          }).allNodeIds;
        expectedError = err "${at}: group 'g' key 'k' mints the identifier '${c}', which is already a registered node's. A registered id is answered from the scope's roots, so this child would be discarded silently. Register the node under another id.";
      };

      # ── item 5 · an identifier the product does not carry ──
      test-an-absent-group-is-not-reachable = {
        expr = (fx.seeded [ (fx.addr 0 [ "s" ]) ]).node (mintNtaId {
          host = "r";
          name = "x";
          group = "nog";
          key = "k";
        });
        expectedError = err "gen-scope.nta: node '${
          mintNtaId {
            host = "r";
            name = "x";
            group = "nog";
            key = "k";
          }
        }' not reachable: NTA 'x' on host 'r' yields no group 'nog'";
      };
      test-an-absent-key-is-not-reachable = {
        expr = (fx.seeded [ (fx.addr 0 [ "s" ]) ]).node (mintNtaId {
          host = "r";
          name = "x";
          group = "g";
          key = "nokey";
        });
        expectedError = err "gen-scope.nta: node '${
          mintNtaId {
            host = "r";
            name = "x";
            group = "g";
            key = "nokey";
          }
        }' not reachable: NTA 'x' on host 'r' yields group 'g' with no key 'nokey'";
      };

      # ── item 6 · the carriage ──
      test-a-key-shared-across-the-halves-is-refused-at-enumeration = {
        expr =
          (genScope.eval { } fx.attributes (
            fx.scopeOf (mkKinds [
              (mkKind { } "leaf")
              (mkKind {
                below = [ "leaf" ];
                spawns.leaf.produced = "leaf";
                spawns.leaf.builder = _: _: {
                  ${c} = {
                    id = c;
                    decls = { };
                  };
                };
                nta.x = _: id: if id == "r" then { g.k = [ (fx.addr 0 [ "s" ]) ]; } else { };
              } "raw")
            ]) (fx.root "raw" { defs = [ { s = { }; } ]; })
          )).allNodeIds;
        # The spawned half's key is refused before the halves compose: a spawned key may not spell
        # an `nta` identifier, even one the spawning node's own channel mints.
        expectedError = err "gen-scope: kind 'raw' spawns 'leaf' and its builder returned a child '${c}', a key in the `nta` identifier space: it spells an identifier the `nta` channel of 'r' itself mints. An `nta` identifier is minted by the substrate from its host's coordinates, so a spawned key may not spell one, whichever host it names. Choose a key that is not an `nta` identifier.";
      };
      # A spawned key that decodes to another host would give the child that host's edge and not its
      # real parent's, so the child would not move when its parent is edited.
      test-a-spawned-key-decoding-to-another-host-is-refused = {
        expr =
          (genScope.eval { } fx.attributes (
            genScope.mkRoots {
              kinds = mkKinds [
                (mkKind { } "leaf")
                (mkKind {
                  below = [ "leaf" ];
                  spawns.leaf.produced = "leaf";
                  spawns.leaf.builder = _: _: {
                    ${
                      mintNtaId {
                        host = "u";
                        name = "x";
                        group = "g";
                        key = "k";
                      }
                    }.decls =
                      { };
                  };
                } "spn")
              ];
              kindById.sn = "spn";
              decls.sn = { };
              parentGraph = genScope.graph.node "sn";
            }
          )).allNodeIds;
        expectedError = err "gen-scope: kind 'spn' spawns 'leaf' and its builder returned a child '${
          mintNtaId {
            host = "u";
            name = "x";
            group = "g";
            key = "k";
          }
        }', a key in the `nta` identifier space: it decodes to host 'u', not 'sn'. An `nta` identifier is minted by the substrate from its host's coordinates, so a spawned key may not spell one, whichever host it names. Choose a key that is not an `nta` identifier.";
      };
      test-a-hand-written-nta-children-is-refused = {
        expr =
          (genScope.eval { } (
            fx.attributes
            // {
              nta-children = _: _: { };
            }
          ) (fx.scopeOf (mkKinds [ fx.tree ]) (fx.root "tree" { defs = [ { } ]; }))).get
            "r"
            "defs";
        expectedError = err "gen-scope.eval: nta: `attributes` declares `nta-children` directly. An `nta` is declared on the KIND it grows from — `mkKind { nta = { <name> = builder; }; }` — so its children are stamped with the host's kind and minted from the host's coordinates. Move the builder onto its host kind's `nta`.";
      };
    };

  # ── `getNta`'s REFUSALS ──
  # One cell per refusal. An absent NTA, group or key is refused with `ntaLookup`'s `nta:` text,
  # naming the host; an unknown or quotient attribute with `getNta`'s own door-named text (R6)
  # rather than `get`'s reused text; and a reader bound to no node — the
  # evaluation's record, or any reader of an evaluation running no `nta` channel — with its own.
  # The value cells are `tests/nta.nix`'s U2.0 block.
  config.flake.testsError.nta-getNta-refusals =
    let
      fx = import ../tests/_fixtures/nta.nix { inherit genScope; };
      inherit (genScope) mintNtaId;
      read =
        evaluator: body:
        (fx.nestWith evaluator {
          reads = body;
          q =
            circular
              {
                carrier = {
                  bottom = 0;
                  leq = a: b: a <= b;
                  height = 1;
                  quotient = true;
                };
              }
              (
                _: _: _:
                0
              );
        }).get
          "r"
          "reads";
      err = msg: {
        type = "ThrownError";
        msg = exactly msg;
      };
      unbound = "gen-scope.nta: `getNta` reads the reading node's own `nta` children, so it is answered only on a body's reader in an evaluation whose kinds declare an NTA. Outside a body, read a child by its identifier with `get`.";
    in
    {
      test-an-absent-nta-is-refused = {
        expr = read genScope.eval (self: _: self.getNta "nope" "g" "b" "v");
        expectedError = err "gen-scope.nta: `getNta`: host 'r' declares no NTA 'nope'";
      };
      test-an-absent-group-is-refused = {
        expr = read genScope.eval (self: _: self.getNta "sub" "nog" "b" "v");
        expectedError = err "gen-scope.nta: `getNta`: NTA 'sub' on host 'r' yields no group 'nog'";
      };
      test-an-absent-key-is-refused = {
        expr = read genScope.eval (self: _: self.getNta "sub" "g" "nokey" "v");
        expectedError = err "gen-scope.nta: `getNta`: NTA 'sub' on host 'r' yields group 'g' with no key 'nokey'";
      };
      # Depth 2: the host is itself an `nta` child, and the refusal names it.
      test-an-absent-key-under-a-child-host-is-refused = {
        expr =
          (fx.nestWith genScope.eval {
            inner = self: _: self.getNta "sub" "g" "nokey" "v";
            reads = self: _: self.getNta "sub" "g" "a" "inner";
          }).get
            "r"
            "reads";
        expectedError = err "gen-scope.nta: `getNta`: NTA 'sub' on host '${
          mintNtaId {
            host = "r";
            name = "sub";
            group = "g";
            key = "a";
          }
        }' yields group 'g' with no key 'nokey'";
      };
      test-an-unknown-attribute-is-refused-by-get = {
        expr = read genScope.eval (self: _: self.getNta "sub" "g" "b" "nosuch");
        expectedError = err "gen-scope.nta: `getNta`: unknown attribute 'nosuch' on NTA 'sub' group 'g' key 'b' of host 'r' (in self.get)";
      };
      test-a-quotient-attribute-is-refused-by-get = {
        expr = read genScope.eval (self: _: self.getNta "sub" "g" "b" "q");
        expectedError = err "gen-scope.nta: `getNta`: 'q' on NTA 'sub' group 'g' key 'b' of host 'r' demands a raw value of a quotient-converged instance — its carrier declares `quotient = true`, so what converged is a class representative under the declared order and not a fixed point of the step; `getNta` reads raw values only (in self.get)";
      };
      test-the-evaluations-own-record-is-unbound = {
        expr = (fx.nestWith genScope.eval { }).getNta "sub" "g" "b" "v";
        expectedError = err unbound;
      };
      test-a-reader-in-an-evaluation-running-no-nta-is-unbound = {
        expr =
          (genScope.eval { }
            {
              children = _: _: { };
              reads = self: _: self.getNta "sub" "g" "b" "v";
            }
            {
              nodes.r = {
                id = "r";
                parent = null;
                decls = { };
              };
              nodeOrder = [ "r" ];
            }
          ).get
            "r"
            "reads";
        expectedError = err unbound;
      };
      test-evalDebug-refuses-an-absent-group = {
        expr = read genScope.evalDebug (self: _: self.getNta "sub" "nog" "b" "v");
        expectedError = err "gen-scope.nta: `getNta`: NTA 'sub' on host 'r' yields no group 'nog'";
      };
      # `getNta`'s own door-named text, not `get`'s reused message: the OLD debug route resolved
      # the child by its minted id through the public `get`, so this cell reads
      # `gen-scope: unknown attribute 'nosuch' on node '<minted-id>'` — leaking the identifier the
      # caller never saw — until the debug accessor applies the attribute directly on the record
      # `ntaMember` already resolved.
      test-evalDebug-refuses-an-unknown-attribute-by-getNta = {
        expr = read genScope.evalDebug (self: _: self.getNta "sub" "g" "b" "nosuch");
        expectedError = err "gen-scope.nta: `getNta`: unknown attribute 'nosuch' on NTA 'sub' group 'g' key 'b' of host 'r' (in self.get)";
      };
      test-evalDebug-refuses-a-quotient-attribute-by-getNta = {
        expr = read genScope.evalDebug (self: _: self.getNta "sub" "g" "b" "q");
        expectedError = err "gen-scope.nta: `getNta`: 'q' on NTA 'sub' group 'g' key 'b' of host 'r' demands a raw value of a quotient-converged instance — its carrier declares `quotient = true`, so what converged is a class representative under the declared order and not a fixed point of the step; `getNta` reads raw values only (in self.get)";
      };
      test-evalDebugs-own-record-is-unbound = {
        expr = (fx.nestWith genScope.evalDebug { }).getNta "sub" "g" "b" "v";
        expectedError = err unbound;
      };
    };

  # ── `getHostAt`'s REFUSALS ──
  # The four refusals, total, in both evaluators: (1) a reader that is not an `nta` child's with no
  # round open, one cell per reader class; (2) an unknown attribute; (3) a quotient attribute, which
  # never reaches the host's accessor, so `get`'s by-id text cannot answer for it at a nested host;
  # (4) no entry at the child's coordinates. 2–4 on each entry path: through the host's `getNta`, and
  # by the child's identifier. The value cells are `tests/nta.nix`'s U2.0′ block.
  config.flake.testsError.nta-getHostAt-refusals =
    let
      fx = import ../tests/_fixtures/nta.nix { inherit genScope; };
      inherit (genScope) mintNtaId;
      q =
        circular
          {
            carrier = {
              bottom = 0;
              leq = a: b: a <= b;
              height = 1;
              quotient = true;
            };
          }
          (
            _: _: _:
            0
          );
      # `hx` is the child's body; `reads` reads child `b` through the root's `getNta`.
      withBody =
        evaluator: body: extra:
        fx.nestWith evaluator (
          {
            inherit (fx) pos;
            inherit q;
            onlyB = _: _: { sub.g.b = 0; };
            hx = body;
            reads = self: _: self.getNta "sub" "g" "b" "hx";
          }
          // extra
        );
      viaGetNta = evaluator: body: (withBody evaluator body { }).get "r" "reads";
      byId =
        evaluator: body:
        (withBody evaluator body { }).get (mintNtaId {
          host = "r";
          name = "sub";
          group = "g";
          key = "b";
        }) "hx";
      atGrandchild =
        evaluator: body:
        (withBody evaluator body {
          readK = self: _: self.getNta "sub" "g" "k" "hx";
          reads = self: _: self.getNta "sub" "g" "a" "readK";
        }).get
          "r"
          "reads";
      err = msg: {
        type = "ThrownError";
        msg = exactly msg;
      };
      unbound = "gen-scope.nta: `getHostAt` reads the reading node's HOST's attribute at the node's own `nta` coordinates, so it is answered only on an `nta` child's reader with no circular round open. A root's or a `children` child's reader, the evaluation's own record, a child's body applied while a round is open, and every reader of an evaluation whose kinds declare no NTA have no host to read.";
      unknown =
        host: key:
        "gen-scope.nta: `getHostAt`: unknown attribute 'nosuch' on host '${host}' of NTA 'sub' group 'g' key '${key}'";
      quotient =
        host: key:
        "gen-scope.nta: `getHostAt`: 'q' on host '${host}' of NTA 'sub' group 'g' key '${key}' demands a raw value of a quotient-converged instance — its carrier declares `quotient = true`, so what converged is a class representative under the declared order and not a fixed point of the step; `getHostAt` reads raw values only";
      noEntry =
        host: a: key:
        "gen-scope.nta: `getHostAt`: host '${host}' attribute '${a}' carries no entry at NTA 'sub' group 'g' key '${key}'";
      hostA = mintNtaId {
        host = "r";
        name = "sub";
        group = "g";
        key = "a";
      };
      noNta =
        evaluator:
        (evaluator { }
          {
            children = _: _: { };
            reads = self: _: self.getHostAt "pos";
          }
          {
            nodes.r = {
              id = "r";
              parent = null;
              decls = { };
            };
            nodeOrder = [ "r" ];
          }
        ).get
          "r"
          "reads";
    in
    {
      # (1) unbound, one cell per reader class.
      test-the-evaluations-own-record-is-unbound = {
        expr = (fx.nestWith genScope.eval { }).getHostAt "pos";
        expectedError = err unbound;
      };
      test-a-roots-reader-is-unbound = {
        expr =
          (withBody genScope.eval (_: _: 0) { reads = self: _: self.getHostAt "pos"; }).get "r"
            "reads";
        expectedError = err unbound;
      };
      # `c` is registered and selected by `children`, in an evaluation that runs the `nta` channel.
      test-a-children-childs-reader-is-unbound = {
        expr =
          let
            nodes = fx.root "tree" { defs = [ { } ]; } // {
              c = {
                id = "c";
                kind = "tree";
                decls.defs = [ { } ];
                parent = "r";
              };
            };
          in
          (genScope.eval { } (
            fx.attributes
            // {
              children = _: id: if id == "r" then { inherit (nodes) c; } else { };
              reads = self: _: self.getHostAt "pos";
            }
          ) (fx.scopeOf (genScope.mkKinds [ fx.tree ]) nodes)).get
            "c"
            "reads";
        expectedError = err unbound;
      };
      # The child's body applied while a round is open runs on the base reader (`getNtaAt`'s
      # round-open arm). No module-tree attribute is `circular`, so Unit 2 never reaches it.
      test-a-childs-body-inside-an-open-round-is-unbound = {
        expr =
          (withBody genScope.eval (self: _: self.getHostAt "pos") {
            ring =
              circular
                {
                  carrier = {
                    bottom = 0;
                    leq = a: b: a <= b;
                    height = 3;
                    quotient = false;
                  };
                }
                (
                  self: id: _:
                  builtins.stringLength (self.get id "reads")
                );
          }).get
            "r"
            "ring";
        expectedError = err unbound;
      };
      test-a-reader-in-an-evaluation-running-no-nta-is-unbound = {
        expr = noNta genScope.eval;
        expectedError = err unbound;
      };
      test-evalDebugs-own-record-is-unbound = {
        expr = (fx.nestWith genScope.evalDebug { }).getHostAt "pos";
        expectedError = err unbound;
      };
      test-evalDebug-a-reader-of-an-id-that-is-no-nta-child-is-unbound = {
        expr =
          (withBody genScope.evalDebug (_: _: 0) { reads = self: _: self.getHostAt "pos"; }).get "r"
            "reads";
        expectedError = err unbound;
      };
      test-evalDebug-a-reader-in-an-evaluation-running-no-nta-is-unbound = {
        expr = noNta genScope.evalDebug;
        expectedError = err unbound;
      };

      # (2) unknown attribute.
      test-an-unknown-attribute-is-refused-through-getNta = {
        expr = viaGetNta genScope.eval (self: _: self.getHostAt "nosuch");
        expectedError = err (unknown "r" "b");
      };
      test-an-unknown-attribute-is-refused-by-id = {
        expr = byId genScope.eval (self: _: self.getHostAt "nosuch");
        expectedError = err (unknown "r" "b");
      };
      test-evalDebug-refuses-an-unknown-attribute-through-getNta = {
        expr = viaGetNta genScope.evalDebug (self: _: self.getHostAt "nosuch");
        expectedError = err (unknown "r" "b");
      };
      test-evalDebug-refuses-an-unknown-attribute-by-id = {
        expr = byId genScope.evalDebug (self: _: self.getHostAt "nosuch");
        expectedError = err (unknown "r" "b");
      };

      # (3) quotient attribute; at a nested host too, where the host's accessor would fall to `get`.
      test-a-quotient-attribute-is-refused-through-getNta = {
        expr = viaGetNta genScope.eval (self: _: self.getHostAt "q");
        expectedError = err (quotient "r" "b");
      };
      test-a-quotient-attribute-is-refused-by-id = {
        expr = byId genScope.eval (self: _: self.getHostAt "q");
        expectedError = err (quotient "r" "b");
      };
      test-a-quotient-attribute-under-a-child-host-is-refused = {
        expr = atGrandchild genScope.eval (self: _: self.getHostAt "q");
        expectedError = err (quotient hostA "k");
      };
      test-evalDebug-refuses-a-quotient-attribute-through-getNta = {
        expr = viaGetNta genScope.evalDebug (self: _: self.getHostAt "q");
        expectedError = err (quotient "r" "b");
      };
      test-evalDebug-refuses-a-quotient-attribute-by-id = {
        expr = byId genScope.evalDebug (self: _: self.getHostAt "q");
        expectedError = err (quotient "r" "b");
      };
      test-evalDebug-refuses-a-quotient-attribute-under-a-child-host = {
        expr = atGrandchild genScope.evalDebug (self: _: self.getHostAt "q");
        expectedError = err (quotient hostA "k");
      };

      # (4) no entry at the child's coordinates: the host's `onlyB` carries key `b` only, and its
      # `n` is not a set at all.
      test-no-entry-at-the-childs-coordinates-is-refused-through-getNta = {
        expr =
          (withBody genScope.eval (self: _: self.getHostAt "onlyB") {
            reads = self: _: self.getNta "sub" "g" "a" "hx";
          }).get
            "r"
            "reads";
        expectedError = err (noEntry "r" "onlyB" "a");
      };
      test-a-host-attribute-that-is-no-set-is-refused-by-id = {
        expr = byId genScope.eval (self: _: self.getHostAt "n");
        expectedError = err (noEntry "r" "n" "b");
      };
      test-no-entry-under-a-child-host-is-refused = {
        expr = atGrandchild genScope.eval (self: _: self.getHostAt "onlyB");
        expectedError = err (noEntry hostA "onlyB" "k");
      };
      test-evalDebug-refuses-no-entry-through-getNta = {
        expr =
          (withBody genScope.evalDebug (self: _: self.getHostAt "onlyB") {
            reads = self: _: self.getNta "sub" "g" "a" "hx";
          }).get
            "r"
            "reads";
        expectedError = err (noEntry "r" "onlyB" "a");
      };
      test-evalDebug-refuses-no-entry-by-id = {
        expr = byId genScope.evalDebug (self: _: self.getHostAt "n");
        expectedError = err (noEntry "r" "n" "b");
      };
      test-evalDebug-refuses-no-entry-under-a-child-host = {
        expr = atGrandchild genScope.evalDebug (self: _: self.getHostAt "onlyB");
        expectedError = err (noEntry hostA "onlyB" "k");
      };
    };
}
