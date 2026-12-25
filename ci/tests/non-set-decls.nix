# A NODE'S `decls` THAT IS NOT AN ATTRIBUTE SET IS REFUSED BY NAME WHEREVER THE LIBRARY INTERPRETS IT
# (den-hoag-pn626).
#
# The readers that interpret a node's `decls` are `mkRoots` (an entry, and the formal itself), the
# spawn handle, the fold accessor's `nodeData` and `subtypeOf`. Each refuses a non-set value by its
# own name, catchably, when it reads it, and never before: no walk, no check of a node nobody read.
# Reading a record back (`ev.node id`, `allNodes`, a `children`-returned record) is not validation:
# a hand-built record comes back as it was built, which the G4r cells pin.
#
# The message half of every refusal here is a cell in `ci/tests-error/non-set-decls.nix`.
{ genScope, genGraph, ... }:
let
  S = genScope;
  F = import ./_fixtures/non-set-decls.nix { inherit genScope genGraph; };
  inherit (F)
    bad
    attrs0
    R
    both
    handBuilt
    evalOf
    foldOf
    spawned
    succeeds
    ;
  allFalse = builtins.mapAttrs (_: _: false) bad;
  allTrue = builtins.mapAttrs (_: _: true) bad;
  typeNames = builtins.mapAttrs (_: builtins.typeOf) bad;

  # `n` carries the non-set value `v`; `m` declares `k = 2`.
  evBad = v: evalOf (handBuilt { k = 2; } { decls = v; });
  foldBad = v: foldOf (handBuilt { k = 2; } { decls = v; });
  # `n` carries no `decls` field at all.
  absent = handBuilt { k = 2; } { };
in
{
  flake.tests.non-set-decls = {
    # ── G2: the formal is tested where it is first forced, and nowhere earlier ──
    # A throwing `decls` formal survives every key-set read of the record; the positive control is
    # the vertex order, which reads it.
    test-G2-a-key-set-read-does-not-force-the-decls-formal = {
      expr =
        let
          r = S.mkRoots {
            parentGraph = S.graph.node "a";
            decls = throw "never forced";
          };
        in
        {
          hasNodes = builtins.tryEval (r ? nodes);
          names = succeeds (builtins.attrNames r);
          kinds = succeeds (r.kinds or null);
          order = succeeds r.nodeOrder;
        };
      expected = {
        hasNodes = {
          success = true;
          value = true;
        };
        names = true;
        kinds = true;
        order = false;
      };
    };
    # An unread entry is never forced, through the record and through `subtypeOf`.
    test-G2-an-unread-entry-is-never-forced = {
      expr =
        let
          r = S.mkRoots {
            decls = {
              n = throw "never forced";
              m.k = 2;
            };
          };
        in
        {
          read = r.nodes.m.decls.k;
          subtype = S.subtypeOf { } (evalOf r) "m" "m";
        };
      expected = {
        read = 2;
        subtype = true;
      };
    };

    # ── G3: `mkRoots` refuses every non-set kind catchably ──
    test-G3-a-non-set-entry-is-refused-catchably-under-both-constructors = {
      expr = both (c: builtins.mapAttrs (_: v: succeeds (R c { decls.n = v; }).nodes.n.decls) bad);
      expected = both (_: allFalse);
    };
    test-G3-a-non-set-decls-formal-is-refused-catchably = {
      expr = builtins.mapAttrs (_: v: succeeds (R "plain" { decls = v; }).nodeOrder) bad;
      expected = allFalse;
    };

    # ── G4: each library reader refuses a hand-built non-set `decls` catchably, every kind ──
    test-G4-the-spawn-handle-refuses-every-non-set-kind = {
      expr = builtins.mapAttrs (_: v: succeeds (spawned "host" { decls = v; } "n-kid")) bad;
      expected = allFalse;
    };
    test-G4-nodeData-refuses-every-non-set-kind = {
      expr = builtins.mapAttrs (_: v: succeeds ((foldBad v).accessor.nodeData "n")) bad;
      expected = allFalse;
    };
    # The defaulting read is refused too: the reader, not the caller's `or`, decides the value.
    test-G4-nodeData-refuses-under-a-defaulting-read = {
      expr = builtins.mapAttrs (
        _: v: succeeds (((foldBad v).accessor.nodeData "n").region or "default")
      ) bad;
      expected = allFalse;
    };
    test-G4-subtypeOf-refuses-a-non-set-first-operand = {
      expr = builtins.mapAttrs (_: v: succeeds (S.subtypeOf { } (evBad v) "n" "m")) bad;
      expected = allFalse;
    };
    test-G4-subtypeOf-refuses-a-non-set-second-operand = {
      expr = builtins.mapAttrs (_: v: succeeds (S.subtypeOf { } (evBad v) "m" "n")) bad;
      expected = allFalse;
    };

    # ── G4s: a bad sibling nobody reads changes no answer ──
    test-G4s-nodeData-of-a-good-sibling-answers = {
      expr = builtins.mapAttrs (_: v: ((foldBad v).accessor.nodeData "m").k) bad;
      expected = builtins.mapAttrs (_: _: 2) bad;
    };
    test-G4s-subtypeOf-a-good-sibling-with-itself-answers = {
      expr = builtins.mapAttrs (_: v: S.subtypeOf { } (evBad v) "m" "m") bad;
      expected = allTrue;
    };
    # `n` is a `leaf`, so nothing spawns from it and its `decls` is never served.
    test-G4s-a-good-host-beside-a-bad-leaf-spawns = {
      expr = builtins.mapAttrs (_: v: spawned "leaf" { decls = v; } "m-kid") bad;
      expected = builtins.mapAttrs (_: _: [ "m-kid-set" ]) bad;
    };
    # An empty first operand names no key, so the bad second operand is never demanded.
    test-G4s-subtypeOf-from-an-empty-node-never-demands-the-other = {
      expr = builtins.mapAttrs (
        _: v: S.subtypeOf { } (evalOf (handBuilt { } { decls = v; })) "m" "n"
      ) bad;
      expected = allTrue;
    };

    # ── G4r: reading a record back is not validation (the documented position) ──
    # A hand-built record is returned as it was built, its `decls` the caller's own data. A change
    # in either direction is then a visible decision rather than a drift.
    test-G4r-a-raw-node-read-returns-the-record-as-built = {
      expr = builtins.mapAttrs (_: v: builtins.typeOf ((evBad v).node "n").decls) bad;
      expected = typeNames;
    };
    test-G4r-allNodes-returns-the-record-as-built = {
      expr = builtins.mapAttrs (_: v: builtins.typeOf (evBad v).allNodes.n.decls) bad;
      expected = typeNames;
    };
    test-G4r-a-children-returned-record-is-returned-as-built = {
      expr = builtins.mapAttrs (
        _: v:
        let
          scope = handBuilt { k = 2; } { decls = v; };
          ev = S.eval { } (
            attrs0
            // {
              children = _: id: if id == "m" then { inherit (scope.nodes) n; } else { };
            }
          ) scope;
        in
        builtins.typeOf (ev.get "m" "children").n.decls
      ) bad;
      expected = typeNames;
    };

    # ── An absent `decls` field reads as `{ }` at every reader (den-hoag-g7wij) ──
    # The spawn handle and `nodeData` serve `{ }` for a record with no `decls` field, and
    # `subtypeOf` reads it the same way rather than aborting on the missing attribute.
    test-g7wij-an-absent-decls-field-reads-as-empty-at-every-reader = {
      expr = {
        subtypeFrom = S.subtypeOf { } (evalOf absent) "n" "m";
        subtypeTo = S.subtypeOf { } (evalOf absent) "m" "n";
        nodeData = (foldOf absent).accessor.nodeData "n";
        spawn = spawned "host" { } "n-kid";
      };
      expected = {
        subtypeFrom = true;
        subtypeTo = false;
        nodeData = { };
        spawn = [ "n-kid-set" ];
      };
    };
  };
}
