{ genScope, ... }:
let
  read = import ./_fixtures/cursor.nix genScope "a";
in
{
  flake.tests.nta.test-three-steps-preserve-the-minted-child = {
    expr = read.byStep;
    expected = read.byName;
  };
}
