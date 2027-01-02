# Shared bench lock resolver: delegates lock-graph traversal to `../default.nix`'s own
# `fetch.resolve` (full `lock.root` + direct edge + `follows` path traversal; no duplicated
# walker and no naive `"root"` string assumption).
let
  seam = import ../default.nix {
    dep = segs: segs;
    wire = args: args;
  };
  inherit (seam.fetch) resolve;
  lockedOf =
    lockData: segs:
    lockData.nodes.${resolve lockData (if builtins.isList segs then segs else [ segs ])}.locked;
  fetchLocked =
    node:
    builtins.fetchTree (
      if node.type == "tarball" then
        {
          inherit (node)
            type
            url
            narHash
            ;
        }
      else
        {
          inherit (node)
            type
            owner
            repo
            rev
            narHash
            ;
        }
    );
  fetchFrom = lockData: segs: fetchLocked (lockedOf lockData segs);
in
{
  inherit
    resolve
    lockedOf
    fetchLocked
    fetchFrom
    ;
  inherit (seam) lock;
  fetch = fetchFrom seam.lock;
}
