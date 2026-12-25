# The message halves of `ci/tests/edges-channel.nix`'s two refusals (den-hoag-7nqvq): a spawn
# builder forging its child's edge index, and a `decls` entry that is not an attribute set.
{
  genScope,
  genPreludeLib,
  ...
}:
let
  H = import ./_helpers.nix { inherit genScope genPreludeLib; };
  inherit (H) exactly;
  S = genScope;
  forged = S.eval { } { children = _: _: { }; } (
    S.mkRoots {
      kinds = S.mkKinds [
        (S.mkKind { } "leaf")
        (S.mkKind {
          below = [ "leaf" ];
          spawns.leaves = {
            produced = "leaf";
            builder = _handle: id: {
              "leaf@${id}" = {
                decls = { };
                labelledEdges.forged = [ "x" ];
              };
            };
          };
        } "host")
      ];
      parentGraph = S.graph.node "h";
      kindById.h = "host";
    }
  );
in
{
  config.flake.testsError.edges-channel-refusals = {
    test-a-spawned-child-carrying-its-own-edges-is-refused-by-name = {
      expr = forged.allNodeIds;
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: kind 'host' spawns 'leaves' and its builder returned a child 'leaf@h' carrying its own `labelledEdges`. A node's edge index is the one `mkRoots` builds from the declared edge graphs, and a spawned child declares none: an index chosen while the spawn fires is an edge graph nothing declared. Drop the field.";
      };
    };
    test-a-non-set-decls-is-refused-by-name-where-it-is-read = {
      expr = (S.mkRoots { decls.n = 5; }).nodes.n.decls;
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.mkRoots: `decls` gives node 'n' an int, not an attribute set. A node's declarations are an attribute set of named fields: `decls` maps each node id to one. Put the value under a field name.";
      };
    };
  };
}
