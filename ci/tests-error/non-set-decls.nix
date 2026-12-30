# The message halves of `ci/tests/non-set-decls.nix`'s refusals (den-hoag-pn626): a node's `decls`
# that is not an attribute set, refused by the reader that interprets it, under that reader's own
# name. The text is `lib/non-set-decls.nix`'s, one message for every reader; it names the value's
# TYPE and never the value, so a lambda is refused as readably as an int.
{
  genScope,
  genGraph,
  genPreludeLib,
  ...
}:
let
  H = import ./_helpers.nix { inherit genScope genPreludeLib; };
  inherit (H) exactly;
  S = genScope;
  F = import ../tests/_fixtures/non-set-decls.nix { inherit genScope genGraph; };
  inherit (F)
    R
    handBuilt
    subtype
    foldOf
    spawned
    ;
  bad' = v: handBuilt { k = 2; } { decls = v; };
  foldBad = v: foldOf (handBuilt { k = 2; } { decls = v; });
  refused = msg: {
    type = "ThrownError";
    msg = exactly msg;
  };
  tail = "not an attribute set. A node's declarations are an attribute set of named fields: `decls` maps each node id to one. Put the value under a field name.";
in
{
  config.flake.testsError.non-set-decls-refusals = {
    # ── G1: an entry, under both node constructors ──
    test-G1-mkRoots-refuses-an-int-entry-plain-constructor = {
      expr = (R "plain" { decls.n = 5; }).nodes.n.decls;
      expectedError = refused "gen-scope.mkRoots: `decls` gives node 'n' an int, ${tail}";
    };
    test-G1-mkRoots-refuses-a-string-entry-plain-constructor = {
      expr = (R "plain" { decls.n = "s"; }).nodes.n.decls;
      expectedError = refused "gen-scope.mkRoots: `decls` gives node 'n' a string, ${tail}";
    };
    test-G1-mkRoots-refuses-an-int-entry-kindValue-constructor = {
      expr = (R "kv" { decls.n = 5; }).nodes.n.decls;
      expectedError = refused "gen-scope.mkRoots: `decls` gives node 'n' an int, ${tail}";
    };
    test-G1-mkRoots-refuses-a-string-entry-kindValue-constructor = {
      expr = (R "kv" { decls.n = "s"; }).nodes.n.decls;
      expectedError = refused "gen-scope.mkRoots: `decls` gives node 'n' a string, ${tail}";
    };

    # ── G2: the formal itself, refused where the vertex order first reads it ──
    test-G2-mkRoots-refuses-a-non-set-decls-formal = {
      expr = (S.mkRoots { decls = 5; }).nodeOrder;
      expectedError = refused "gen-scope.mkRoots: `decls` must be an attribute set mapping each node id to its declarations, not an int.";
    };

    # ── G4: the library readers, on a hand-built record ──
    test-G4-listing-needs-the-hosts-names = {
      expr = spawned "host" { decls = 5; } "n-kid";
      expectedError = refused "gen-scope: names of host 'n' spawn 'kid' cannot be known. Supply parseParent.";
    };
    test-G4-the-spawn-handle-refuses-an-int-decls = {
      expr = S.childrenIds (F.evalOf (F.replaced "host" { decls = 5; })) "n";
      expectedError = refused "gen-scope.spawnHandle.node: `decls` gives node 'n' an int, ${tail}";
    };
    test-G4-the-spawn-handle-refuses-a-lambda-decls = {
      expr = S.childrenIds (F.evalOf (F.replaced "host" { decls = x: x; })) "n";
      expectedError = refused "gen-scope.spawnHandle.node: `decls` gives node 'n' a lambda, ${tail}";
    };
    test-G4-nodeData-refuses-an-int-decls = {
      expr = (foldBad 5).accessor.nodeData "n";
      expectedError = refused "gen-scope.nodeData: `decls` gives node 'n' an int, ${tail}";
    };
    test-G4-nodeData-refuses-a-lambda-decls = {
      expr = (foldBad (x: x)).accessor.nodeData "n";
      expectedError = refused "gen-scope.nodeData: `decls` gives node 'n' a lambda, ${tail}";
    };
    test-G4-subtypeOf-refuses-an-int-super = {
      expr = subtype (bad' 5) "m" "n";
      expectedError = refused "gen-scope.subtypeOf: `decls` gives node 'n' an int, ${tail}";
    };
    test-G4-subtypeOf-refuses-a-lambda-super = {
      expr = subtype (bad' (x: x)) "m" "n";
      expectedError = refused "gen-scope.subtypeOf: `decls` gives node 'n' a lambda, ${tail}";
    };
    test-G4-subtypeOf-refuses-an-int-sub = {
      expr = subtype (bad' 5) "n" "m";
      expectedError = refused "gen-scope.subtypeOf: `decls` gives node 'n' an int, ${tail}";
    };
    test-G4-subtypeOf-refuses-a-lambda-sub = {
      expr = subtype (bad' (x: x)) "n" "m";
      expectedError = refused "gen-scope.subtypeOf: `decls` gives node 'n' a lambda, ${tail}";
    };
  };
}
