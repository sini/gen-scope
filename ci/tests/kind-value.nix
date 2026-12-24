# A KIND CARRIES ITS KIND VALUE, AND EVERY NODE OF THAT KIND CARRIES IT.
# The refusals are message cells in `ci/tests-error.nix`'s `kind-value-refusals`; these are the
# admitting half over the same fixtures.
#
# The kind values here are SHAPE fixtures: records carrying gen-schema's tagged sum
# (`kind`, `__mint.minted`) and its total `__sealed` without having been minted. That is the whole
# of what gen-scope reads — it takes no gen-schema input; its door asks `__mint ? minted`, and two
# values at one mark are decided over `__sealed` — so a minted value and this
# fixture cross the door identically. The minted value's behaviour at `sel.kind` is gen-select's to
# test.
{ genScope, ... }:
let
  S = genScope;
  valueOf = name: mark: {
    kind = name;
    __mint.minted = mark;
    __sealed = { };
  };
  hostA = valueOf "host" "host:a";
  # The shape a gen-schema kind with an option default has: a mark beside a sealed component.
  sealedHost = hostA // {
    __sealed."open.options.port.default" = 22;
  };
  sealedReg = S.mkKinds [ (S.mkKind { kindValue = sealedHost; } "host") ];
  leafV = valueOf "leaf" "leaf:l";

  scopeWith =
    kinds:
    S.mkRoots {
      parentGraph = S.graph.node "a";
      kindById.a = "host";
      inherit kinds;
    };
  declared = scopeWith (S.mkKinds [ (S.mkKind { kindValue = hostA; } "host") ]);
  bare = scopeWith (S.mkKinds [ (S.mkKind { } "host") ]);
  kindless = S.mkRoots { parentGraph = S.graph.node "a"; };

  # A `//`-merged registry whose two records under `host` carry the SAME value: coherent.
  plain = S.mkKinds [
    (S.mkKind { } "host")
    (S.mkKind { below = [ "host" ]; } "leaf")
  ];
  withValue = r: v: r // { kindValue = v; };
  mergedCoherent = {
    kinds = {
      host = withValue plain.kinds.host hostA;
      leaf = plain.kinds.leaf // {
        belowKinds.host = withValue plain.kinds.host hostA;
      };
    };
  };

  mergedSealed = {
    kinds = {
      host = withValue plain.kinds.host sealedHost;
      leaf = plain.kinds.leaf // {
        belowKinds.host = withValue plain.kinds.host sealedHost;
      };
    };
  };

  # Hand-built records crossing the eval door: coherent with the registry, omitting the field, and
  # carrying a value in a scope whose registry declares none.
  handBuilt =
    kinds: node:
    (S.eval { } { children = _self: _id: { }; } {
      inherit kinds;
      nodeOrder = [ "a" ];
      nodes.a = {
        id = "a";
        kind = "host";
        parent = null;
        decls = { };
      }
      // node;
    }).allNodeIds;
  valuedReg = S.mkKinds [ (S.mkKind { kindValue = hostA; } "host") ];
  bareReg = S.mkKinds [ (S.mkKind { } "host") ];

  # `host` spawns `leaf` children; both kinds declare a value.
  spawnScope = S.mkRoots {
    parentGraph = S.graph.node "a";
    kindById.a = "host";
    kinds = S.mkKinds [
      (S.mkKind { kindValue = leafV; } "leaf")
      (S.mkKind {
        below = [ "leaf" ];
        kindValue = hostA;
        spawns.leaf.produced = "leaf";
        spawns.leaf.builder = _self: id: {
          sprout = {
            id = "sprout";
            parent = id;
            decls = { };
          };
        };
      } "host")
    ];
  };
  sprout =
    (S.eval { } {
      children = _self: _id: { };
    } spawnScope).get
      "a"
      "derived-children";
in
{
  flake.tests.kind-value = {
    # c7: a scope with no kinds keeps its node record, field for field: no kind value beside the
    # five fields every root carries.
    test-c7-a-kindless-node-carries-no-kind-value = {
      expr = builtins.attrNames kindless.nodes.a;
      expected = [
        "decls"
        "id"
        "kind"
        "labelledEdges"
        "parent"
      ];
    };
    # c13: and so does a kinded scope whose kinds declare no value — the per-scope choice.
    test-c13-a-kinded-scope-declaring-no-value-keeps-the-record = {
      expr = builtins.attrNames bare.nodes.a;
      expected = [
        "decls"
        "id"
        "kind"
        "labelledEdges"
        "parent"
      ];
    };
    # The node carries its kind's value itself — the same reference: one mark, one sealed subject.
    test-a-node-carries-its-kinds-value = {
      expr = declared.nodes.a.kindValue.__mint.minted;
      expected = "host:a";
    };
    test-a-kind-carries-the-value-it-declared = {
      expr = declared.kinds.kinds.host.kindValue.__mint.minted;
      expected = "host:a";
    };
    # c11b: a merge whose records under one name carry one value is admitted.
    test-c11b-a-coherent-merged-registry-is-admitted = {
      expr =
        builtins.attrNames
          (S.mkRoots {
            kindById.a = "host";
            kinds = mergedCoherent;
          }).nodes;
      expected = [ "a" ];
    };
    # C2's admitting half: a hand-built node carrying its kind's own value, one omitting the field
    # (kind-blind, refused by name at `sel.kind`), and one carrying a value in a scope whose registry
    # declares none (the node's own declaration, authoritative there).
    test-C2-a-hand-built-node-carrying-its-kinds-value-is-admitted = {
      expr = handBuilt valuedReg { kindValue = hostA; };
      expected = [ "a" ];
    };
    test-C2-a-hand-built-node-omitting-the-value-is-admitted = {
      expr = handBuilt valuedReg { };
      expected = [ "a" ];
    };
    test-C2-a-node-carried-value-in-a-scope-declaring-none-is-admitted = {
      expr = handBuilt bareReg { kindValue = hostA; };
      expected = [ "a" ];
    };
    # A kind value beside sealed components is admitted and bucketed by its MARK
    # (gen-algebra's `hasMark`/`markOf`), where `identityOf` answers the compared arm for it. Both
    # doors read it: `mkKinds` admission and the eval door's node-against-registry comparison, whose
    # live arm is a node carrying a different kind's value.
    test-a-sealed-kind-value-is-admitted-and-bucketed-by-its-mark = {
      expr = {
        declared = (scopeWith sealedReg).nodes.a.kind;
        coherent = handBuilt sealedReg { kindValue = sealedHost; };
        contradicting = (builtins.tryEval (handBuilt sealedReg { kindValue = leafV; })).success;
      };
      expected = {
        declared = "host";
        coherent = [ "a" ];
        contradicting = false;
      };
    };
    # At one mark the sealed subjects decide, so a node carrying its kind's OWN sealed value
    # is admitted, and so is a `//` merge whose two records carry that one value.
    test-one-sealed-value-at-one-mark-is-one-kind = {
      expr = {
        node = handBuilt sealedReg { kindValue = sealedHost; };
        merge = (scopeWith mergedSealed).nodes.a.kind;
      };
      expected = {
        node = [ "a" ];
        merge = "host";
      };
    };
    # c14: a spawned child carries its PRODUCED kind's value, stamped with its `kind`.
    test-c14-a-spawned-child-carries-its-kinds-value = {
      expr = {
        inherit (sprout.sprout) kind;
        mark = sprout.sprout.kindValue.__mint.minted;
      };
      expected = {
        kind = "leaf";
        mark = "leaf:l";
      };
    };
  };
}
