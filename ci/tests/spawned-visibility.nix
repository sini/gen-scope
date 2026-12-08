# SPAWNED-NODE VISIBILITY AT THE QUERY AND TRAVERSAL SURFACES.
#
# One graph, one node notion (ADR-0012): a spawned node carries an identity, attributes and a
# parent edge exactly as a declared one does, so a query surface that reads the declared
# `children` half alone answers about a DIFFERENT node set than the evaluator materializes.
# These cells pin the composed read (`self._childRecords`) at every site that used to read the
# declared half directly: the five child-direction query entries, the two resolver traversals,
# and the debug evaluator's half of the same surface.
#
# The fixture is shared with the refusal cell in `tests-error.nix` — see
# `_fixtures/spawned-visibility.nix` for why it carries one declared and TWO spawned children.
{ lib, genScope, ... }:
let
  fixture = import ./_fixtures/spawned-visibility.nix { inherit lib genScope; };
  inherit (fixture)
    result
    debugWithParse
    misPointedToChildless
    misPointedToUnresolvable
    correctlyPointed
    ;
  inherit (genScope)
    children
    childrenIds
    siblings
    descendants
    isDescendant
    ;
  sorted = builtins.sort builtins.lessThan;
in
{
  flake.tests."spawned-visibility" = {
    # ★ THE CONTROL, and it is the load-bearing half: the spawn channel really materializes both
    # spawned ids in this run. If the channel were misconfigured, every cell below would go green
    # over an empty question — this one failing beside them is what separates "the query now
    # answers" from "the fixture spawns nothing".
    test-control-spawned-node-materialized = {
      expr = builtins.elem "winnow" result.allNodeIds && builtins.elem "groat" result.allNodeIds;
      expected = true;
    };

    # ── ONE USER ERROR, ONE REFUSAL SHAPE ──
    # A mis-pointed `parseParent` used to fail two ways. A parent that RESOLVES but does not carry
    # the child threw by name; a parent that resolves to NOTHING diverged into `stack overflow;
    # max-call-depth exceeded`, because the fallback walk re-enters `parseParent` through the very
    # child it is looking for. A divergence is not a refusal: it is uncatchable, so the cell below
    # is written as a `tryEval` and it is the catch that carries the verdict — pre-fix the second
    # arm kills the evaluation `tryEval` and all. Which message each arm carries is
    # `spawned-visibility-refusals` in `tests-error.nix`.
    test-both-mis-pointed-parents-refuse-catchably = {
      expr = {
        childless = (builtins.tryEval (misPointedToChildless.node "winnow")).success;
        unresolvable = (builtins.tryEval (misPointedToUnresolvable.node "winnow")).success;
      };
      expected = {
        childless = false;
        unresolvable = false;
      };
    };

    # The control on the same three-way fixture: correctly pointed, the same spawned id resolves.
    # Without it a refusal on both arms would be equally satisfied by a `parseParent` path that
    # had stopped resolving anything.
    test-control-a-correctly-pointed-parent-resolves-the-spawned-node = {
      expr = (correctlyPointed.node "winnow").id;
      expected = "winnow";
    };

    # ── the spawned node appears in structural queries ──
    # In blocks: the selected `husk`, then the spawn's children in its builder's (name) order.
    test-childrenIds-includes-spawned = {
      expr = childrenIds result "millstone";
      expected = [
        "husk"
        "groat"
        "winnow"
      ];
    };
    test-children-record-includes-spawned = {
      expr = builtins.attrNames (children result "millstone");
      expected = [
        "groat"
        "husk"
        "winnow"
      ];
    };
    test-descendants-includes-spawned = {
      expr = sorted (descendants result "millstone");
      expected = [
        "groat"
        "husk"
        "winnow"
      ];
    };
    test-isDescendant-reaches-spawned = {
      expr = isDescendant result "winnow" "millstone";
      expected = true;
    };

    # ── the sibling relation, on the asymmetry it actually has ──
    # The declared child gains its spawned siblings (pre-fix: [ ]).
    test-siblings-declared-child-gains-spawned = {
      expr = siblings result "husk";
      expected = [
        "groat"
        "winnow"
      ];
    };
    # A spawned child already saw its DECLARED sibling (it reads the parent's children, and the
    # parent is declared); what it gains is its OTHER SPAWNED sibling — the cell that can only
    # fail because the fixture carries two. Pre-fix: [ "husk" ].
    test-siblings-spawned-child-gains-other-spawned = {
      expr = siblings result "winnow";
      expected = [
        "husk"
        "groat"
      ];
    };

    # ── the resolver's traversals compose (sites unreachable from any query cell) ──
    test-collection-children-gathers-spawned = {
      expr = sorted (result.get "millstone" "gather-children");
      expected = [
        "groat"
        "husk"
        "winnow"
      ];
    };
    test-collection-siblings-gathers-spawned = {
      expr = sorted (result.get "husk" "gather-siblings");
      expected = [
        "groat"
        "winnow"
      ];
    };

    # ── the debug evaluator keeps the query surface ──
    # Two regressions in one cell: the forgotten debug half (`_childRecords` missing from the
    # debug accessor throws on ANY fixture), and the newly-forced node acquisition — the composed
    # read forces `(ev.node id).kind` through the spawn channel, which on a debug accessor needs
    # `parseParent` for a non-root id and is INVISIBLE on a kindless fixture, which every other
    # debug fixture in this suite tree is. The refusal arm (no `parseParent`, by name) is the
    # message cell in `tests-error.nix`.
    test-debug-query-surface-answers-with-spawned = {
      expr = {
        children = builtins.attrNames (children debugWithParse "millstone");
        childrenIds = childrenIds debugWithParse "millstone";
        siblings = siblings debugWithParse "husk";
        descendants = sorted (descendants debugWithParse "millstone");
        isDescendant = isDescendant debugWithParse "winnow" "millstone";
      };
      expected = {
        children = [
          "groat"
          "husk"
          "winnow"
        ];
        childrenIds = [
          "husk"
          "groat"
          "winnow"
        ];
        siblings = [
          "groat"
          "winnow"
        ];
        descendants = [
          "groat"
          "husk"
          "winnow"
        ];
        isDescendant = true;
      };
    };

    # ── the kindless scope still answers ──
    # The guard that makes the composed read safe is `attributes ? "derived-children"`, a test on
    # the RUNNING attribute set: on a kindless scope the spawn channel does not exist and an
    # unguarded read would throw `unknown attribute 'derived-children'` from a query that answers
    # fine. Seeded-defect form: drop the guard in `childRecordsOf`'s derived half and these two
    # go red while every cell above stays green.
    test-kindless-scope-childrenIds-answers =
      let
        kindlessRoots = genScope.mkRoots {
          parentGraph = genScope.graph.edge {
            from = "kid";
            to = "top";
          };
          importGraph = genScope.graph.empty;
          decls = {
            top = { };
            kid = { };
          };
          kindById = { };
        };
        kindless = genScope.eval { } {
          children = _self: id: lib.filterAttrs (_: n: n.parent == id) kindlessRoots.nodes;
          imports = _self: _id: [ ];
        } kindlessRoots;
      in
      {
        expr = {
          childrenIds = childrenIds kindless "top";
          descendants = descendants kindless "top";
        };
        expected = {
          childrenIds = [ "kid" ];
          descendants = [ "kid" ];
        };
      };
  };
}
