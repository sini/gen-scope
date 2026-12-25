{
  genScope,
  genGraph,
  genPreludeLib,
  ...
}:
let
  root = import ../tests/_fixtures/cursor-root.nix { inherit genScope genGraph; };
  read = import ../tests/_fixtures/cursor.nix genScope;
  refuses = first: msg: {
    expr = (read first).byStep;
    expectedError = {
      type = "ThrownError";
      msg = "^" + genPreludeLib.escapeRegex msg + "$";
    };
  };
in
{
  flake.testsError.nta-cursor = {
    test-misplaced-terminal = refuses "wrong" "gen-scope.nta: `getNta`: NTA 'x' on host 'r' yields no group '[\"wrong\",\"b\",\"c\"]'";
    test-indexed-root-refuses-empty-path = {
      expr = root {
        armed = false;
        paired = true;
        via = true;
      };
      expectedError = {
        type = "ThrownError";
        msg =
          "^"
          + genPreludeLib.escapeRegex "gen-scope.nta: `getNta`: NTA 'x' on host 'r' yields no group '[]'"
          + "$";
      };
    };
    test-integer-step = refuses 42 "gen-scope.nta: indexed family: expected a string step";
  };
}
