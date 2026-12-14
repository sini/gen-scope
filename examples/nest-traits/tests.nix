args@{
  lib,
  genScope,
  nest,
  genSchema,
  aspects,
  genAlgebra,
  genGraph,
}:
let
  parts = [
    (import ./tests/smoke.nix args)
    (import ./tests/dom.nix args)
    (import ./tests/css.nix args)
    (import ./tests/selectors.nix args)
    (import ./tests/traits.nix args)
    (import ./tests/genScope-tests.nix args)
    (import ./tests/demo.nix args)
    (import ./tests/edge-cases.nix args)
    (import ./tests/setup-tests.nix args)
    (import ./tests/graph-queries.nix args)
  ];
  allKeys = lib.concatMap builtins.attrNames parts;
in
if builtins.length allKeys == builtins.length (lib.unique allKeys) then
  lib.foldl' (acc: part: acc // part) { } parts
else
  throw "examples/nest-traits/tests.nix: duplicate suite key across split test files"
