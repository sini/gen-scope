{ genScope, genPreludeLib, ... }:
let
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
    test-integer-step = refuses 42 "gen-scope.nta: indexed family: expected a string step";
  };
}
