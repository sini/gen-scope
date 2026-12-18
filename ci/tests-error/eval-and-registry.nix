{
  genScope,
  genPreludeLib,
  genAlgebra,
  genIdentity,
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
  # ── THE MATERIALIZATION WITH NO CONTAINMENT RELATION TO WALK ──
  # An evaluation declaring no `children` has nothing to descend, and it used to descend `{ }`
  # from every node and hand back the entry points as the tree. The catchability half and the
  # discriminating control — a graph whose nodes GENUINELY have no children, which must keep
  # answering — are in `tests/eval.nix`; what is pinned here is that the refusal names the
  # undeclared attribute rather than the node's own emptiness, since those are the two readings
  # the defect confused.
  config.flake.testsError.eval-refusals =
    let
      chainScope = genScope.mkRoots {
        parentGraph = genScope.graph.overlays [
          (genScope.graph.edge {
            from = "a";
            to = "root";
          })
          (genScope.graph.edge {
            from = "c";
            to = "a";
          })
        ];
        decls = {
          root = { };
          a = { };
          c = { };
        };
      };
    in
    {
      test-materialization-without-a-children-attribute-refuses-by-name = {
        expr = builtins.attrNames ((genScope.eval { } { } chainScope).subtreeOf "root");
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: cannot descend from 'root': this evaluation declares no `children` attribute, so there is no containment relation to walk and a materialization would answer the entry points alone — a partial tree with nothing marking it partial. A node that genuinely has no children is a declared `children` answering `{ }`, which is a different answer and stays available. Declare `children`, or read the node set through `scope.nodeOrder`, which needs no descent.";
        };
      };
    };

  # ── THE DECLARED-NAME TABLES' REFUSALS ──
  # `eval` classifies each attribute once per evaluation, and every reader tests "declared and not
  # quotient" as one selection with a default. The default IS the encoding of an undeclared name,
  # so each site that reads the tables has a cell here for the input its default decides: an
  # undeclared and a quotient name at an `nta` child's own reader (its record's `get`), an undeclared
  # name at `get`, and a record declaring `quotient` without being a circular declaration. The
  # `getNta` sites' cells are `nta-getNta-refusals` above.
  config.flake.testsError.eval-declared-name-refusals =
    let
      fx = import ../tests/_fixtures/nta.nix { inherit genScope; };
      child = genScope.mintNtaId {
        host = "r";
        name = "sub";
        group = "g";
        key = "b";
      };
      # The root reads its child's `probe` through `getNta`; the child's body reads `attr` at its
      # OWN identifier, so the read goes through the child's record reader.
      childReads =
        attr:
        (fx.nestWith genScope.eval {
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
          probe = self: id: if id == "r" then self.getNta "sub" "g" "b" "probe" else self.get id attr;
        }).get
          "r"
          "probe";
      err = msg: {
        type = "ThrownError";
        msg = exactly msg;
      };
    in
    {
      test-an-undeclared-name-at-a-childs-own-reader-is-refused-by-name = {
        expr = childReads "nosuch";
        expectedError = err "gen-scope: unknown attribute 'nosuch' on node '${child}'";
      };
      test-a-quotient-name-at-a-childs-own-reader-is-refused = {
        expr = childReads "q";
        expectedError = err "gen-scope: self.get 'q' on '${child}' demands a raw value of a quotient-converged instance — its carrier declares `quotient = true`, so what converged is a class representative under the declared order and not a fixed point of the step. Read it with `getRepresentative`, which returns it tagged.";
      };
      test-an-undeclared-name-at-get-is-refused-as-unknown = {
        expr = (fx.nestWith genScope.eval { }).get "r" "nosuch";
        expectedError = err "gen-scope: unknown attribute 'nosuch' on node 'r'";
      };
      test-a-quotient-record-that-is-not-circular-is-refused-as-malformed = {
        expr = (fx.nestWith genScope.eval { m.carrier.quotient = true; }).get "r" "m";
        expectedError = err "gen-scope: attribute 'm' on 'r' is declared as a record that is not a circular declaration — an attribute is a function `self: id: value`, or the record `circular { carrier = { bottom; leq; height; quotient; }; } step` returns; anything else is refused by name rather than reaching Nix as an anonymous call error";
      };
    };

  # ── THE ARGUMENT-BINDING CONSTRUCTOR'S REFUSALS ──
  # The admitting half is `flake.tests.argument-binding`. The route set is closed, so a misspelt route
  # is refused rather than minting an id nothing else mints; `definer` is required exactly on
  # `moduleArgs`. The missing-field and non-set refusals are the door table's (`door-checks`).
  config.flake.testsError.argument-binding-refusals =
    let
      thrown = expr: msg: {
        expr = builtins.deepSeq expr expr;
        expectedError = {
          type = "ThrownError";
          msg = exactly msg;
        };
      };
      b =
        r:
        genScope.argumentBinding (
          {
            scope = "root";
            name = "pkgs";
          }
          // r
        );
    in
    {
      test-an-unknown-route-is-refused-by-name =
        thrown (b { supplyRoute = "specialArg"; })
          "gen-scope.argumentBinding: 'specialArg' is not a supply route; the routes are closed (accepted: 'context', 'specialArgs', 'moduleArgs', 'wrap')";
      test-moduleArgs-without-a-definer-is-refused =
        thrown (b { supplyRoute = "moduleArgs"; })
          "gen-scope.argumentBinding: supplyRoute 'moduleArgs' requires a definer, the module that defines the argument";
      test-an-empty-definer-on-moduleArgs-is-refused =
        thrown
          (b {
            supplyRoute = "moduleArgs";
            definer = "";
          })
          "gen-scope.argumentBinding: supplyRoute 'moduleArgs' requires a non-empty definer; an empty one would make every module so keyed one binding";
      test-a-definer-on-another-route-is-refused =
        thrown
          (b {
            supplyRoute = "wrap";
            definer = "/m.nix";
          })
          "gen-scope.argumentBinding: a definer is given on supplyRoute 'wrap', and only 'moduleArgs' takes one";
      test-a-scope-that-is-not-a-string-is-refused = thrown (b {
        scope = {
          name = "root";
        };
        supplyRoute = "context";
      }) "gen-scope.argumentBinding: scope: got set, expected a scope identifier (a string)";
    };

  # ── THE KIND REGISTRY'S ADMISSION, BY MESSAGE ──
  # The registry doors decide a TYPE: every entry a kind `mkKinds` minted, filed under its own name,
  # and coherent with every resolved `below` that reaches it (`cascade.nix`, `kindSetDefect`). Each
  # door mints its OWN refusal naming ITSELF; a message naming the cascade for a defect at `eval`'s
  # door sends a reader to a call they did not make.
  #
  # THAT these fire, and that a minted registry and the no-kinds cases still pass, are in
  # `tests/registry-admission.nix`, whose `tryEval` cells carry the part no message can.
  #
  # ★ THE NON-ATTRSET ARM IS NOT COSMETIC. Before the guard, `kinds = [ … ]` reached
  # `unregisteredKinds`, whose `kinds.kinds or { }` falls back to `{ }` on a list — so a
  # mis-TYPED registry was reported as an unregistered KIND, naming the wrong defect at the wrong
  # argument.
  config.flake.testsError.registry-admission-refusals =
    let
      spawnOf = suffix: _self: id: {
        "${id}-${suffix}" = {
          id = "${id}-${suffix}";
          parent = id;
          decls = { };
        };
      };

      # G4: `mkKind` BUILDS this, and what it builds is a declaration the fold cannot mint.
      selfNaming = genScope.mkKind {
        below = [ "k" ];
        spawns.k.produced = "k";
        spawns.k.builder = spawnOf "i";
      } "k";
      declarationRegistry = {
        kinds.k = selfNaming;
      };

      # G3: two registries built from disagreeing declarations, merged with `//`.
      okKinds = genScope.mkKinds [
        (genScope.mkKind { } "item")
        (genScope.mkKind {
          below = [ "item" ];
          spawns.item.produced = "item";
          spawns.item.builder = spawnOf "i";
        } "k")
      ];
      upKinds = genScope.mkKinds [
        (genScope.mkKind { } "k")
        (genScope.mkKind {
          below = [ "k" ];
          spawns.k.produced = "k";
          spawns.k.builder = spawnOf "i";
        } "item")
      ];
      merged = okKinds // {
        kinds = okKinds.kinds // {
          inherit (upKinds.kinds) item;
        };
      };

      # C4: a minted host updated with `//`, its `below` and its `spawns` both extended, so the
      # door admits it and the evaluator finds no resolved record for the new key.
      edited = okKinds // {
        kinds = okKinds.kinds // {
          k = okKinds.kinds.k // {
            below = okKinds.kinds.k.below ++ [ "extra" ];
            spawns = okKinds.kinds.k.spawns // {
              extra = {
                produced = "extra";
                builder = spawnOf "e";
              };
            };
          };
        };
      };

      # The hand-built record — the route the constructor does not stand in front of.
      handBuilt = kinds: {
        nodes.root = {
          id = "root";
          kind = "k";
          parent = null;
          decls = { };
        };
        nodeOrder = [ "root" ];
        inherit kinds;
      };
      attributes.children = _self: _id: { };

      buildWith =
        kinds:
        genScope.mkRoots {
          parentGraph = genScope.graph.node "root";
          kindById.root = "k";
          decls.root = { };
          inherit kinds;
        };

      # The invariant frame, with the entry name and the detail left to the cell.
      registryRefusal =
        entry: detail:
        "gen-scope.${entry}: `scope.kinds` must be a kind registry, whose `kinds` maps each name to the kind `mkKinds` minted under it; ${detail}. Mint the kinds with `mkKinds` over their declarations and pass the result.";

      declarationDetail = ''holds entries that are not minted kinds: ["`k` is a kind declaration built by `mkKind`, not a kind `mkKinds` minted: pass the declarations through `mkKinds`"]'';
      mergeDetail = "files under 'k' a kind that differs from the kind 'k' that entry 'item' resolved in its `below` (compared on `name`, `below`, `depth`, the `spawns` labels and their produced kinds, the `nta` key set, the on-demand `nta` names and the kind value). Two different kinds share one name — a merge of registries built from different declarations";
    in
    {
      # G4 — the EVALUATOR, on a hand-built registry of declarations: a TYPE refusal naming it.
      test-G4-eval-refuses-a-registry-of-declarations-by-name = {
        expr = (genScope.eval { } attributes (handBuilt declarationRegistry)).allNodeIds;
        expectedError = {
          type = "ThrownError";
          msg = exactly (registryRefusal "eval" declarationDetail);
        };
      };

      # And on a NON-attrset, where the type is all there is to name.
      test-eval-names-the-type-of-a-registry-that-is-not-an-attrset = {
        expr = (genScope.eval { } attributes (handBuilt [ selfNaming ])).allNodeIds;
        expectedError = {
          type = "ThrownError";
          msg = exactly (registryRefusal "eval" "received a list");
        };
      };

      # G3 / C1 — the merge, refused by name at the evaluator's door.
      test-G3-eval-refuses-a-merge-filing-two-kinds-under-one-name = {
        expr = (genScope.eval { } attributes (handBuilt merged)).allNodeIds;
        expectedError = {
          type = "ThrownError";
          msg = exactly (registryRefusal "eval" mergeDetail);
        };
      };

      # The same merge reaching the evaluator through a record `mkRoots` built for a valid registry:
      # an ordinary `//` update, `mapAttrs` and `listToAttrs` each define `kinds` anew, so the
      # constructor's admission does not carry and the door decides the merge, by the same name.
      test-G3-eval-refuses-a-merge-updated-into-a-built-record = {
        expr = (genScope.eval { } attributes (buildWith okKinds // { kinds = merged; })).allNodeIds;
        expectedError = {
          type = "ThrownError";
          msg = exactly (registryRefusal "eval" mergeDetail);
        };
      };
      test-G3-eval-refuses-a-merge-mapped-into-a-built-record = {
        expr =
          (genScope.eval { } attributes (
            builtins.mapAttrs (n: v: if n == "kinds" then merged else v) (buildWith okKinds)
          )).allNodeIds;
        expectedError = {
          type = "ThrownError";
          msg = exactly (registryRefusal "eval" mergeDetail);
        };
      };
      test-G3-eval-refuses-a-merge-rebuilt-into-a-built-record = {
        expr =
          (genScope.eval { } attributes (
            let
              s = buildWith okKinds;
            in
            builtins.listToAttrs (
              map (n: {
                name = n;
                value = if n == "kinds" then merged else s.${n};
              }) (builtins.attrNames s)
            )
          )).allNodeIds;
        expectedError = {
          type = "ThrownError";
          msg = exactly (registryRefusal "eval" mergeDetail);
        };
      };
      # A nodes-only update keeps the constructor's registry and still meets the record's own checks.
      test-eval-refuses-a-built-record-whose-node-order-was-updated-away = {
        expr = (genScope.eval { } attributes (buildWith okKinds // { nodeOrder = "root"; })).allNodeIds;
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.eval: `scope` must be the record returned by `mkRoots` ({ nodes, nodeOrder }); received an attrset whose `nodeOrder` is a string, not a list. A node map alone does not carry the declared order — pass the whole record.";
        };
      };

      # C4 — the evaluator's own refusal of a spawn key with no resolved kind to stamp.
      test-C4-a-spawn-with-no-resolved-kind-names-host-key-and-kind = {
        expr = (genScope.eval { } attributes (handBuilt edited)).allNodeIds;
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: node 'root' of kind 'k' spawns 'extra', and its kind resolves no kind 'extra' in its `below`: the kind record was updated after `mkKinds` minted it. A spawned node's kind is the minted record its host's kind resolved, so a spawn with none has no kind to stamp. Declare the kinds through `mkKinds` rather than editing a minted kind.";
        };
      };

      # The CONSTRUCTOR names itself: a record refused before it forms is a defect at a different
      # call site from one refused as it is read, and a caller fixes them in different places.
      test-G4-mkRoots-refuses-a-registry-of-declarations-by-name = {
        expr = (buildWith declarationRegistry).nodeOrder;
        expectedError = {
          type = "ThrownError";
          msg = exactly (registryRefusal "mkRoots" declarationDetail);
        };
      };

      test-mkRoots-names-the-type-of-a-registry-that-is-not-an-attrset = {
        expr = (buildWith [ selfNaming ]).nodeOrder;
        expectedError = {
          type = "ThrownError";
          msg = exactly (registryRefusal "mkRoots" "received a list");
        };
      };

      # An invalid registry mints no record at all, even with no roots: forcing it, reading its
      # `kinds`, or evaluating it each meets the constructor's refusal, so no record carrying the
      # constructor's `kinds` exists for a later door to pass.
      test-mkRoots-with-no-roots-refuses-a-merge-when-forced = {
        expr = builtins.seq (genScope.mkRoots { kinds = merged; }) null;
        expectedError = {
          type = "ThrownError";
          msg = exactly (registryRefusal "mkRoots" mergeDetail);
        };
      };
      test-mkRoots-with-no-roots-refuses-a-merge-when-kinds-is-read = {
        expr = builtins.attrNames (genScope.mkRoots { kinds = merged; }).kinds;
        expectedError = {
          type = "ThrownError";
          msg = exactly (registryRefusal "mkRoots" mergeDetail);
        };
      };
      test-mkRoots-with-no-roots-refuses-a-merge-when-evaluated = {
        expr = (genScope.eval { } attributes (genScope.mkRoots { kinds = merged; })).allNodeIds;
        expectedError = {
          type = "ThrownError";
          msg = exactly (registryRefusal "mkRoots" mergeDetail);
        };
      };

      test-G3-mkRoots-refuses-the-same-merge-by-name = {
        expr = (buildWith merged).nodeOrder;
        expectedError = {
          type = "ThrownError";
          msg = exactly (registryRefusal "mkRoots" mergeDetail);
        };
      };

      # A hand-built registry whose kind carries a spawn named
      # `type`, outside its `below` and with a builder that throws, is refused BY NAME before any
      # builder is forced. The door's empty-set guard compares `{ } != k.spawns`; the other operand
      # order reads the left set's `type` attribute (Nix asks whether both sides are derivations)
      # and surfaces the caller's throw in place of this refusal, on every evaluator.
      test-F1-mkRoots-refuses-a-spawn-outside-below-without-forcing-its-builder = {
        expr =
          (buildWith (
            okKinds
            // {
              kinds = okKinds.kinds // {
                k = okKinds.kinds.k // {
                  spawns = okKinds.kinds.k.spawns // {
                    type = {
                      produced = "outside";
                      builder = throw "a spawn builder the door must not force";
                    };
                  };
                };
              };
            }
          )).nodeOrder;
        expectedError = {
          type = "ThrownError";
          msg = exactly (
            registryRefusal "mkRoots" ''holds entries that are not minted kinds: ["`k` declares a spawn outside its own `below` set"]''
          );
        };
      };

      # The third evaluator entry, which shares the guard and must not borrow another's name.
      # Read through `node`, and the accessor is load-bearing. The guard fires when a field of
      # `requireScope`'s RESULT is selected: `trace` and `getTraced` are assembled without reaching
      # the scope and report "no error was caught" against a live guard, while `allNodes` and
      # `allNodeIds` throw this entry's OWN materialization refusal first and would pin this cell to
      # that message instead. Only a read that reaches a node reaches the registry.
      test-G4-evalDebug-refuses-a-registry-of-declarations-under-its-own-name = {
        expr = (genScope.evalDebug { } attributes (handBuilt declarationRegistry)).node "root";
        expectedError = {
          type = "ThrownError";
          msg = exactly (registryRefusal "evalDebug" declarationDetail);
        };
      };
    };

  # ── A KIND'S VALUE, REFUSED BY NAME AT EVERY DOOR IT CROSSES ──
  # Each cell pins its MESSAGE: before the value had a door, the name and the hand-written stand-in
  # were refused alike, by `mkKind`'s closed options, so a cell reading only that a refusal fired
  # stays green on the tree this suite exists to move off. The admitting half is `ci/tests/kind-value.nix`.
  config.flake.testsError.kind-value-refusals =
    let
      standIn = {
        kind = "host";
        options = { };
      };
      valueOf = name: mark: {
        kind = name;
        __mint.minted = mark;
        __sealed = { };
      };
      # Two kind values at ONE mark, differing only at a sealed component (an option
      # `default`, which gen-schema seals as a lambda) — two declarations the mark cannot separate.
      sealedAt = d: valueOf "host" "host:a" // { __sealed."open.options.port.default" = _: d; };
      kD = sealedAt 22;
      kD23 = sealedAt 23;
      collision = "two declarations of 'host' mint one identity and are unequal only at sealed component(s) 'open.options.port.default': a sealed component is compared by its seal, the whole value under Nix `==`, where two separately built functions are never equal, so two separate constructions are refused even where the values they compute are equal; a sealed component has no identity, because identity is minted from inert structure alone: migrate it to a first-order term, a registered constructor over inert arguments, so that it mints";
      handNode =
        regValue: nodeValue:
        (genScope.eval { } { children = _self: _id: { }; } {
          kinds = mkKinds [ (mkKind { kindValue = regValue; } "host") ];
          nodeOrder = [ "a" ];
          nodes.a = {
            id = "a";
            kind = "host";
            parent = null;
            decls = { };
            kindValue = nodeValue;
          };
        }).allNodeIds;
      plain = mkKinds [
        (mkKind { } "host")
        (mkKind { below = [ "host" ]; } "leaf")
      ];
      withValue = r: v: r // { kindValue = v; };
      buildWith =
        kinds:
        (genScope.mkRoots {
          kindById.a = "host";
          inherit kinds;
        }).nodes;
      registryRefusal =
        detail:
        "gen-scope.mkRoots: `scope.kinds` must be a kind registry, whose `kinds` maps each name to the kind `mkKinds` minted under it; ${detail}. Mint the kinds with `mkKinds` over their declarations and pass the result.";
    in
    {
      # c3: the hand-written stand-in carries no mint, so it is not a kind value.
      test-c3-mkKind-refuses-a-hand-written-stand-in = {
        expr = mkKind { kindValue = standIn; } "host";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.mkKind: kind 'host' carries a `kindValue` with no mint-backed mark (`__mint.minted`); a hand-written `{ kind = ...; ... }` is not a kind value: take the kind from a schema";
        };
      };
      # c4: a name is a reference, not a declaration.
      test-c4-mkKind-refuses-a-kind-name = {
        expr = mkKind { kindValue = "host"; } "host";
        expectedError = {
          type = "ThrownError";
          msg = exactly ''gen-scope.mkKind: kind 'host' carries the kind name "host" as its `kindValue`; a name is a reference, not a kind declaration: pass the kind value itself (e.g. `schema.widget`)'';
        };
      };
      # A marked value whose `__sealed` is not a set of sealed subjects is refused at the door,
      # so `sameKindValue`'s equal-sealed fast path only ever compares two sets.
      test-mkKind-refuses-a-kind-value-whose-sealed-subjects-are-not-a-set = {
        expr = mkKind {
          kindValue = valueOf "host" "host:a" // {
            __sealed = null;
          };
        } "host";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.mkKind: kind 'host' carries a `kindValue` whose `__sealed` is a null, not an attribute set of sealed subjects: take the kind from a gen-schema that stamps it";
        };
      };
      test-mkKind-refuses-a-kind-value-of-another-type = {
        expr = mkKind { kindValue = 42; } "host";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.mkKind: kind 'host' carries a `kindValue` that is a int, not a kind value";
        };
      };
      # c10: a minted record edited past `mkKind` meets the same shape arm at the registry door.
      test-c10-mkRoots-refuses-a-forged-kind-value = {
        expr = buildWith { kinds.host = withValue plain.kinds.host standIn; };
        expectedError = {
          type = "ThrownError";
          msg = exactly (
            registryRefusal ''holds entries that are not minted kinds: ["`host` carries a `kindValue` with no mint-backed mark (`__mint.minted`); a hand-written `{ kind = ...; ... }` is not a kind value: take the kind from a schema"]''
          );
        };
      };
      # The presence arm: a record hand-built without the field is refused by naming it.
      test-mkRoots-refuses-a-kind-record-carrying-no-kind-value-field = {
        expr = buildWith { kinds.host = builtins.removeAttrs plain.kinds.host [ "kindValue" ]; };
        expectedError = {
          type = "ThrownError";
          msg = exactly (
            registryRefusal ''holds entries that are not minted kinds: ["`host` carries no `kindValue` field"]''
          );
        };
      };
      # C1: a spawn builder choosing its child's kind value, refused beside the builder `kind` arm,
      # whether or not the produced kind declares one (it was admitted, or silently overwritten).
      test-C1-a-spawn-builder-carrying-a-kind-value-is-refused-by-name = {
        expr =
          (genScope.eval { } { children = _self: _id: { }; } (
            genScope.mkRoots {
              parentGraph = genScope.graph.node "a";
              kindById.a = "host";
              kinds = mkKinds [
                (mkKind { } "svc")
                (mkKind {
                  below = [ "svc" ];
                  spawns.svc.produced = "svc";
                  spawns.svc.builder = _self: id: {
                    kid = {
                      id = "kid";
                      parent = id;
                      decls = { };
                      kindValue = valueOf "host" "host:b";
                    };
                  };
                } "host")
              ];
            }
          )).get
            "a"
            "derived-children";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: kind 'host' spawns 'svc' and its builder returned a child 'kid' carrying its own `kindValue`. A spawn does not choose its child's kind value any more than its kind: the value is the one the produced kind declares (`mkKind { kindValue = …; }`), stamped by the substrate with its `kind` — a value chosen while the spawn fires is one no kind declared. Drop the field.";
        };
      };
      # C2: a hand-built node of registered `host` carrying a value `host` does not declare.
      test-C2-eval-refuses-a-node-whose-kind-value-contradicts-its-kind = {
        expr =
          (genScope.eval { } { children = _self: _id: { }; } {
            kinds = mkKinds [ (mkKind { kindValue = valueOf "host" "host:a"; } "host") ];
            nodeOrder = [ "a" ];
            nodes.a = {
              id = "a";
              kind = "host";
              parent = null;
              decls = { };
              kindValue = valueOf "host" "host:b";
            };
          }).allNodeIds;
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.eval: node 'a' of kind 'host' carries a `kindValue` that is not the one its kind declares (compared by the kind value's mark and, at an equal mark, its sealed subjects). A node of a registered kind carries its kind's value, and a different one gives the node two kinds that disagree. Build the scope with `mkRoots`, which stamps the value, or carry the kind's own value.";
        };
      };
      # A node carrying a value at its kind's mark that differs only at a sealed component is
      # refused by name, naming the node, its kind and the component (gen-algebra's
      # `sealedCollisionEq`, as gen-schema's and gen-select's `kindEq` decide the same pair).
      test-eval-refuses-a-node-whose-kind-value-differs-only-at-a-sealed-component = {
        expr = handNode kD kD23;
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.eval: node 'a' of kind 'host': carry the kind's own value (`mkRoots` stamps it); two constructions of one kind are two kinds: ${collision}";
        };
      };
      # A marked value carrying no `__sealed` cannot be decided at an equal mark: refused by
      # name, as gen-schema's `kindSubject` refuses it, never read as "nothing sealed".
      test-eval-refuses-an-equal-mark-value-carrying-no-sealed-subjects = {
        expr = handNode kD (builtins.removeAttrs kD [ "__sealed" ]);
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.eval: node 'a' of kind 'host': carry the kind's own value (`mkRoots` stamps it); two constructions of one kind are two kinds: the kind value 'host' carries a mark but no sealed subjects (`__sealed`), so an equal mark cannot be decided; take the kind from a gen-schema that stamps both";
        };
      };
      # The registry door decides a `//` merge the same way.
      test-mkRoots-refuses-a-merge-whose-kind-values-differ-only-at-a-sealed-component = {
        expr = buildWith {
          kinds = {
            host = withValue plain.kinds.host kD;
            leaf = plain.kinds.leaf // {
              belowKinds.host = withValue plain.kinds.host kD23;
            };
          };
        };
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: the kind registry files under 'host' a kind whose value is not the one entry 'leaf' resolved in its `below`: file the one kind value under both (`mkKinds` shares it); two constructions of one kind are two kinds: ${collision}";
        };
      };
      # c11: a merge filing under `host` a kind whose value differs from the one `leaf` resolved.
      test-c11-mkRoots-refuses-a-merge-whose-kind-values-differ = {
        expr = buildWith {
          kinds = {
            host = withValue plain.kinds.host (valueOf "host" "host:a");
            leaf = plain.kinds.leaf // {
              belowKinds.host = withValue plain.kinds.host (valueOf "host" "host:b");
            };
          };
        };
        expectedError = {
          type = "ThrownError";
          msg = exactly (
            registryRefusal "files under 'host' a kind that differs from the kind 'host' that entry 'leaf' resolved in its `below` (compared on `name`, `below`, `depth`, the `spawns` labels and their produced kinds, the `nta` key set, the on-demand `nta` names and the kind value). Two different kinds share one name — a merge of registries built from different declarations"
          );
        };
      };
    }
    # ★ Two kind values at one mark whose sealed component is a registered
    # construction, each side a different `//` extension of it. The two maps are equal (one stale
    # subject) and each carries the departure record `componentsPreimage` wrote, so the hoisted
    # equal-map `true` must not decide them: the node door refuses them by name, as gen-schema's
    # `kindEq` does. Live controls: two constructions of one term are one kind value; another term
    # is a different one.
    // (
      let
        mk = genAlgebra.mkIntensional genIdentity.hashIdentity {
          revision = 1;
          members.mk = _: v: builtins.isInt v;
        } "mk";
        c0 = mk 0;
        over =
          c:
          valueOf "host" "host:a"
          // {
            __sealed =
              (genAlgebra.componentsPreimage genIdentity.hashIdentity [
                {
                  path = [
                    "options"
                    "n"
                    "type"
                  ];
                  value = c;
                }
              ]).sealed;
          };
      in
      {
        test-K1-eval-refuses-a-node-whose-kind-value-is-another-extension-of-one-construction = {
          expr = handNode (over (c0 // { includes = [ "A" ]; })) (over (c0 // { includes = [ "B" ]; }));
          expectedError = {
            type = "ThrownError";
            msg = exactly "gen-scope.eval: node 'a' of kind 'host': carry the kind's own value (`mkRoots` stamps it); two constructions of one kind are two kinds: 'host' holds component(s) 'options.n.type' that are not the value their producer completed: a `//` over it keeps its mark while changing what the mark stands for; build the change through its producer";
          };
        };
        test-K1-eval-refuses-a-node-whose-kind-value-is-another-term = {
          expr = handNode (over c0) (over (mk 1));
          expectedError = {
            type = "ThrownError";
            msg = exactly "gen-scope.eval: node 'a' of kind 'host' carries a `kindValue` that is not the one its kind declares (compared by the kind value's mark and, at an equal mark, its sealed subjects). A node of a registered kind carries its kind's value, and a different one gives the node two kinds that disagree. Build the scope with `mkRoots`, which stamps the value, or carry the kind's own value.";
          };
        };
        test-K1-eval-admits-a-node-whose-kind-value-is-another-construction-of-one-term = {
          expr = handNode (over c0) (over (mk 0));
          expected = [ "a" ];
        };
      }
    );

  # ── THE CONTAINMENT LABEL'S REFUSALS (den-hoag-f77c8 U1a) ──
  # A builder asserting its child's `containedAs`, an `mkRoots` label naming no vertex or not a
  # string, and the spawn entry's shape refusal: an entry that is not `{ produced; builder; }`, the
  # retired kind-keyed form `<kind> = builder` among them. The admitting half is
  # `tests/contained-as.nix`.
  config.flake.testsError.contained-as-refusals =
    let
      hostWith =
        spawns:
        genScope.mkKind {
          below = [ "needle" ];
          inherit spawns;
        } "host";
      evWith =
        spawns:
        genScope.eval { parseParent = id: if id == "h" then null else "h"; } { children = _: _: { }; } (
          genScope.mkRoots {
            kinds = genScope.mkKinds [
              (genScope.mkKind { } "needle")
              (hostWith spawns)
            ];
            parentGraph = genScope.graph.node "h";
            kindById.h = "host";
          }
        );
      ntaShapedFull = genScope.mintNtaId {
        host = "h";
        name = "sub";
        group = "g";
        key = "k";
      };
    in
    {
      test-A3-a-builder-asserting-the-label-is-refused-by-name = {
        expr =
          (evWith {
            needles = {
              produced = "needle";
              builder = _: id: {
                "${id}/x" = {
                  containedAs = "asserted";
                  decls = { };
                };
              };
            };
          }).node
            "h/x";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: kind 'host' spawns 'needles' and its builder returned a child 'h/x' carrying its own `containedAs`. A spawn does not choose the label of its child's containment edge any more than its kind: the label is the key its entry is declared under, answered by the substrate's `containedAs` query from that entry — a label chosen while the spawn fires is one no declaration states. Drop the field.";
        };
      };
      # K1: a spawned key spelling a whole `nta` identifier of its own host is refused at the spawn,
      # under the entry's label, so the query never meets it as a spawned child.
      test-K1-a-spawned-key-spelling-its-hosts-nta-identifier-is-refused-by-name = {
        expr =
          (evWith {
            needles = {
              produced = "needle";
              builder = _: _: {
                ${ntaShapedFull}.decls = { };
              };
            };
          }).node
            ntaShapedFull;
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: kind 'host' spawns 'needles' and its builder returned a child '${ntaShapedFull}', a key in the `nta` identifier space: it spells an identifier the `nta` channel of 'h' itself mints. An `nta` identifier is minted by the substrate from its host's coordinates, so a spawned key may not spell one, whichever host it names. Choose a key that is not an `nta` identifier.";
        };
      };
      test-A5-a-root-label-naming-no-vertex-is-refused-by-name = {
        expr =
          (genScope.mkRoots {
            parentGraph = genScope.graph.node "r";
            containedAs.nowhere = "hosts";
          }).nodes;
        expectedError = {
          type = "ThrownError";
          msg = exactly ''gen-scope.mkRoots: `containedAs` labels ["nowhere"], which name no vertex of this scope. A label is answered for the root it names, so it labels a vertex the contributions, `decls` or `kindById` declare.'';
        };
      };
      test-A5-a-root-label-that-is-not-a-string-is-refused-by-name = {
        expr =
          (genScope.mkRoots {
            parentGraph = genScope.graph.node "r";
            containedAs.r = 1;
          }).nodes;
        expectedError = {
          type = "ThrownError";
          msg = exactly ''gen-scope.mkRoots: `containedAs` gives ["r"] a label that is not a string. A root's label is the name of the registry containing it.'';
        };
      };
      test-A6-the-retired-kind-keyed-form-is-refused-by-name = {
        expr = builtins.deepSeq (hostWith { needle = _: _: { }; }) null;
        expectedError = {
          type = "ThrownError";
          msg = exactly ''gen-scope.mkKind: kind 'host' declares spawn entr(ies) ["needle"] that are not an attribute set of exactly `produced` (the produced kind's name, a string) and `builder`. A spawn entry is `<label> = { produced = "<kind>"; builder = self: id: …; }`.'';
        };
      };
      test-A6-an-entry-that-is-not-produced-and-builder-is-refused-by-name = {
        expr = builtins.deepSeq (hostWith { needles.produced = "needle"; }) null;
        expectedError = {
          type = "ThrownError";
          msg = exactly ''gen-scope.mkKind: kind 'host' declares spawn entr(ies) ["needles"] that are not an attribute set of exactly `produced` (the produced kind's name, a string) and `builder`. A spawn entry is `<label> = { produced = "<kind>"; builder = self: id: …; }`.'';
        };
      };
      test-A6-an-entry-producing-a-kind-outside-below-is-refused-by-name = {
        expr = builtins.deepSeq (hostWith {
          threads = {
            produced = "thread";
            builder = _: _: { };
          };
        }) null;
        expectedError = {
          type = "ThrownError";
          msg = exactly ''gen-scope.mkKind: kind 'host' declares a spawn producing kind(s) ["thread"] that its `below` set ["needle"] does not carry. A spawn's produced kind must be BELOW its host's, which is what makes the expansion descend a rank that strictly decreases — declare the kind in `below`, or spawn a kind that is already there.'';
        };
      };
    };
}
