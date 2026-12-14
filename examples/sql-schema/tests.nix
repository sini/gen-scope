args@{
  lib,
  sql,
  genSchema,
  genGraph,
}:
let
  inherit (sql) schema fleet;
  partArgs = args // {
    inherit schema fleet;
  };
  parts = [
    (import ./tests/schema.nix partArgs)
    (import ./tests/fleet.nix partArgs)
    (import ./tests/graph.nix partArgs)
    (import ./tests/sql.nix partArgs)
    (import ./tests/ddl.nix partArgs)
    (import ./tests/acl-and-reachability.nix partArgs)
    (import ./tests/nixos-and-bind.nix partArgs)
    (import ./tests/rules-and-integration.nix partArgs)
  ];
  allKeys = lib.concatMap builtins.attrNames parts;
in
if builtins.length allKeys == builtins.length (lib.unique allKeys) then
  lib.foldl' (acc: part: acc // part) { } parts
else
  throw "examples/sql-schema/tests.nix: duplicate suite key across split test files"
