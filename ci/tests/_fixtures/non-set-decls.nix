# A NODE'S `decls` THAT IS NOT AN ATTRIBUTE SET (den-hoag-pn626): the fixtures both halves read, the
# admitting cells in `ci/tests/non-set-decls.nix` and `ci/tests/build-nodes.nix` and the message cells
# in `ci/tests-error/non-set-decls.nix`.
#
# Three routes to a node `n` whose `decls` is a non-set value `v`:
# - `mkRoots { decls.n = v; }`, through either node constructor (`R`);
# - a scope written by hand, with no `mkRoots` record anywhere (`handBuilt`), which `requireScope`
#   admits and which therefore reaches the library readers without passing `mkRoots`' test;
# - an `mkRoots` record whose `n` is replaced by hand (`replaced`), for the spawn handle, which needs
#   registered kinds.
{ genScope, genGraph }:
let
  S = genScope;

  # Every `builtins.typeOf` answer that is not "set".
  bad = {
    int = 5;
    string = "s";
    list = [ 1 ];
    lambda = x: x;
    null = null;
    bool = true;
    path = ./non-set-decls.nix;
    float = 1.5;
  };

  attrs0 = {
    children = _: _: { };
    marks = _: _: [ ];
  };

  # ── THE TWO NODE CONSTRUCTORS ──
  # `mkRoots` chooses the constructor carrying `kindValue` exactly when some registered kind declares
  # one (`lib/build-nodes.nix` `nodeOf`). The kind value is a shape fixture, as in
  # `ci/tests/kind-value.nix`.
  kvKinds = S.mkKinds [
    (S.mkKind {
      kindValue = {
        kind = "host";
        __mint.minted = "host:a";
        __sealed = { };
      };
    } "host")
  ];
  R =
    ctor: args:
    S.mkRoots (
      if ctor == "kv" then
        args
        // {
          kinds = kvKinds;
          kindById = {
            n = "host";
          }
          // (if (args.decls or { }) ? m then { m = "host"; } else { });
        }
      else
        args
    );
  ctors = [
    "plain"
    "kv"
  ];
  # A reading under both constructors, keyed by constructor.
  both =
    f:
    builtins.listToAttrs (
      map (c: {
        name = c;
        value = f c;
      }) ctors
    );

  # ── THE HAND-BUILT SCOPE ──
  # `n` carries `nFields` (a `decls` field or none); `m` carries `mDecls`.
  handBuilt = mDecls: nFields: {
    nodes = {
      n = {
        id = "n";
        kind = null;
        parent = null;
      }
      // nFields;
      m = {
        id = "m";
        kind = null;
        parent = null;
        decls = mDecls;
      };
    };
    nodeOrder = [
      "n"
      "m"
    ];
  };
  evalOf = scope: S.eval { } attrs0 scope;
  # `subtypeOf` reads both records through `resolve`, so its evaluation declares the relations a
  # resolution traverses (none here: each record is its own scope) and the options name the rules, as
  # `records.nix` does. Field types compare by equality.
  recOptions = {
    wf = S.wellFormed {
      alphabet = [ "R" ];
      expression = "R*";
    };
    order = S.labelOrder {
      alphabet = [ "R" ];
      layers = [ [ "R" ] ];
      endOfPath = -1;
    };
    typeSubtype = { sub, super, ... }: sub == super;
  };
  subtype =
    scope: sub: super:
    S.subtypeOf recOptions (S.eval { } (
      attrs0
      // {
        imports = _: _: [ ];
        edges-R = _: _: [ ];
      }
    ) scope) { inherit sub super; };
  foldOf =
    scope:
    S.foldEquations { } {
      inherit scope;
      parseParent = _: null;
      schedule.equations.children = {
        name = "children";
        kind = "nta";
        readsAttrs = [ ];
        stratum = "structural";
        compute = _: _: { };
      };
      declaredDependencies = genGraph.mkDeclaredEdges { };
    };

  # ── THE SPAWN ROUTE ──
  # A `host` spawns one `kid` per host, named by the TYPE of the host's `decls` as the spawn handle
  # serves it; a `leaf` spawns nothing. `n`'s record is replaced by hand: its kind is `nKind`, and its
  # `decls` field is whatever `nFields` carries.
  spawnKinds = S.mkKinds [
    (S.mkKind { } "kid")
    (S.mkKind { } "leaf")
    (S.mkKind {
      below = [ "kid" ];
      spawns.kid = {
        produced = "kid";
        builder = handle: id: { "${id}-kid-${builtins.typeOf (handle.node id).decls}" = { }; };
      };
    } "host")
  ];
  replaced =
    nKind: nFields:
    let
      r = S.mkRoots {
        kinds = spawnKinds;
        parentGraph = S.graph.nodes [
          "n"
          "m"
        ];
        kindById = {
          n = nKind;
          m = "host";
        };
        decls = {
          m.k = 2;
          n.k = 1;
        };
      };
    in
    r
    // {
      nodes = r.nodes // {
        n = removeAttrs r.nodes.n [ "decls" ] // nFields;
      };
    };
  # The spawned ids under `prefix`.
  spawned =
    nKind: nFields: prefix:
    builtins.filter (i: builtins.substring 0 (builtins.stringLength prefix) i == prefix)
      (evalOf (replaced nKind nFields)).allNodeIds;

  # The value as a cell reads it: forced whole, and a caught throw read as the token `REFUSED`.
  dig =
    v:
    let
      t = builtins.tryEval (builtins.deepSeq v v);
    in
    if t.success then t.value else "REFUSED";
  # Whether a read is refused catchably: `false` for a caught throw.
  succeeds = v: (builtins.tryEval (builtins.deepSeq v v)).success;
in
{
  inherit
    bad
    attrs0
    R
    ctors
    both
    handBuilt
    evalOf
    subtype
    foldOf
    replaced
    spawned
    dig
    succeeds
    ;
}
