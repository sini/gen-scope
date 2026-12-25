{ genScope, genGraph, ... }:
let
  root = import ./_fixtures/cursor-root.nix { inherit genScope genGraph; };
  read = import ./_fixtures/cursor.nix genScope "a";
in
{
  flake.tests.nta.test-three-steps-preserve-the-minted-child = {
    expr = read.byStep;
    expected = read.byName;
  };
  flake.tests.nta.test-empty-path-and-empty-string-step = {
    expr =
      builtins.concatMap
        (
          armed:
          builtins.concatMap
            (via: [
              (root {
                inherit armed via;
                paired = false;
              })
              (root {
                inherit armed via;
                paired = false;
                blank = true;
              })
              (root {
                inherit armed via;
                paired = true;
                blank = true;
              })
            ])
            [
              false
              true
            ]
        )
        [
          false
          true
        ];
    expected = builtins.genList (_: 7) 12;
  };
}
