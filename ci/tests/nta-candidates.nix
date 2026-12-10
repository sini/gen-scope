# A CANDIDATE GROUP (`mkCandidates`): an `nta` group answered as its members plus a statement of
# whether they are all the group's children. A complete one reads as a closed group; an incomplete
# one answers its members by key and refuses a miss and every enumeration that reaches it, while a
# closed sibling group of the same host still answers. The fixture is `_fixtures/nta.nix`'s `raw`.
{ genScope, ... }:
let
  fx = import ./_fixtures/nta.nix { inherit genScope; };
  inherit (genScope) mintNtaId mkCandidates;
  fails = v: !(builtins.tryEval (builtins.deepSeq v v)).success;
  idOf =
    group: key:
    mintNtaId {
      host = "r";
      name = "x";
      inherit group key;
    };
  seed = [ (fx.addr 0 [ "s" ]) ];
  run =
    incomplete:
    fx.rawRun (
      _: _: {
        g = mkCandidates {
          members.k = seed;
          inherit incomplete;
        };
        h.j = seed;
      }
    );
  complete = run null;
  incomplete = run "an open child";
in
{
  flake.tests.nta-candidates = {
    test-a-complete-candidate-group-enumerates-as-a-closed-group = {
      expr = builtins.sort builtins.lessThan complete.allNodeIds;
      expected = builtins.sort builtins.lessThan [
        "r"
        (idOf "g" "k")
        (idOf "h" "j")
      ];
    };
    test-an-incomplete-group-answers-its-member-by-key = {
      expr = (incomplete.node (idOf "g" "k")).parent;
      expected = "r";
    };
    test-an-incomplete-groups-member-reads-its-seed = {
      expr = incomplete.get (idOf "g" "k") "defs";
      expected = [ { } ];
    };
    test-an-incomplete-group-refuses-a-key-it-does-not-hold = {
      expr = fails (incomplete.node (idOf "g" "other"));
      expected = true;
    };
    test-an-incomplete-group-refuses-enumeration = {
      expr = fails incomplete.allNodeIds;
      expected = true;
    };
    test-a-closed-sibling-group-still-answers-by-key = {
      expr = (incomplete.node (idOf "h" "j")).parent;
      expected = "r";
    };
    # The raw channel through `get`: a complete group reads as its members' key set, never the candidate record's
    # own fields; an incomplete one refuses, and a closed sibling group still reads.
    test-get-presents-a-complete-candidate-group-as-its-members = {
      expr = builtins.attrNames (complete.get "r" "nta-children").x.g;
      expected = [ "k" ];
    };
    test-get-refuses-an-incomplete-candidate-group = {
      expr = fails (builtins.attrNames (incomplete.get "r" "nta-children").x.g);
      expected = true;
    };
    test-get-still-presents-a-closed-sibling-group = {
      expr = builtins.attrNames (incomplete.get "r" "nta-children").x.h;
      expected = [ "j" ];
    };
    test-mkCandidates-refuses-members-that-are-not-an-attrset = {
      expr = fails (mkCandidates {
        members = [ ];
      });
      expected = true;
    };
    test-mkCandidates-refuses-an-incomplete-that-is-not-a-string = {
      expr = fails (mkCandidates {
        members = { };
        incomplete = 1;
      });
      expected = true;
    };
    # The facade exports the marker as a literal, so nothing else ties it to the tag `mkCandidates`
    # stamps and the evaluator tests: a drifted literal would leave every other cell green.
    test-the-exported-marker-is-the-tag-mkCandidates-stamps = {
      expr = (mkCandidates { members = { }; })._type == genScope.ntaCandidatesMarker;
      expected = true;
    };
  };
}
