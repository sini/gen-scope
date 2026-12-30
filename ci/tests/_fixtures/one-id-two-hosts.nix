# One id spawned by two hosts, shared by the served and the refused cells so each refusal is earned
# on a program whose control answers.
{ genScope, genGraph }:
let
  bodies = {
    imports = _: _: [ ];
    marks = _: _: [ ];
    children = _: _: { };
    at = self: id: (self.node id).decls.at or "none";
  };
  run =
    {
      hosts ? [
        "db"
        "web"
      ],
      builder,
      opts ? { },
      attrs ? { },
      hostExtra ? { },
      shared ? [ ],
      evalWith ? genScope.eval,
    }:
    let
      kinds = genScope.mkKinds [
        (genScope.mkKind { } "job")
        (genScope.mkKind (
          {
            below = [ "job" ];
            spawns.job = {
              produced = "job";
              inherit builder;
            };
          }
          // hostExtra
        ) "host")
      ];
      each =
        ids: value:
        builtins.listToAttrs (
          map (name: {
            inherit name value;
          }) ids
        );
    in
    evalWith opts (bodies // attrs) (
      genScope.mkRoots {
        inherit kinds;
        parentGraph = genScope.graph.nodes (hosts ++ shared);
        decls = each (hosts ++ shared) { };
        kindById = each hosts "host" // each shared "job";
      }
    );

  same = _: id: { backup.decls.at = "${id} nightly"; };
  equal = _: _: { backup.decls.at = "nightly"; };
  own = _: id: { "backup@${id}".decls.at = "${id} nightly"; };
  # The third host's builder fails, so a read that reaches it says so.
  failing = _: id: if id == "zeta" then throw "zeta's builder failed" else own null id;
  # A host broken in one stated way beside `own` hosts, its names still readable.
  broken = {
    record = id: { "backup@${id}" = throw "a broken record"; };
    refused = id: {
      "backup@${id}" = { };
      db = { };
    };
    twice = _: [
      {
        name = "x";
        value = { };
      }
      {
        name = "x";
        value = { };
      }
    ];
  };
  # Each of `readers` names its child after the child of the reader before it, the first after db's.
  chain =
    readers:
    let
      at = builtins.listToAttrs (
        builtins.genList (i: {
          name = builtins.elemAt readers i;
          value = i;
        }) (builtins.length readers)
      );
    in
    run {
      hosts = [ "db" ] ++ readers;
      opts.parseParent =
        key:
        if key == "backup@db" then
          "db"
        else if key == "copy0" then
          builtins.head readers
        else if key == "copy1" then
          builtins.elemAt readers 1
        else
          null;
      builder =
        handle: id:
        if id == "db" then
          own null id
        else
          {
            "copy${toString at.${id}}".decls.at = "x";
            "seen ${
              (handle.node (if at.${id} == 0 then "backup@db" else "copy${toString (at.${id} - 1)}")).decls.at
            } by ${id}".decls.at =
              id;
          };
    };
  toHost = host: { parseParent = id: if id == "backup" then host else null; };
  exported = { inherit (genScope) parseParent; };

  # A host that also grows an `nta` child of its own kind, which spawns as its host does.
  grown = builder: opts: {
    hosts = [ "db" ];
    inherit builder opts;
    attrs.defs = _: _: [ { x = 1; } ];
    hostExtra.nta.grow =
      _: id:
      if id == "db" then
        {
          g.k = [
            {
              attr = "defs";
              def = 0;
              at = [ "x" ];
            }
          ];
        }
      else
        { };
  };

  # Three kinds deep: each root spawns `mid-<root>`, which spawns the key `leafKey` names.
  nested =
    leafKey: opts: attrs:
    genScope.eval opts (bodies // attrs) (
      genScope.mkRoots {
        parentGraph = genScope.graph.nodes [
          "a"
          "b"
        ];
        kinds = genScope.mkKinds [
          (genScope.mkKind { } "leaf")
          (genScope.mkKind {
            below = [ "leaf" ];
            spawns.leaf = {
              produced = "leaf";
              builder = _: id: { ${leafKey id}.decls.at = id; };
            };
          } "mid")
          (genScope.mkKind {
            below = [ "mid" ];
            spawns.mid = {
              produced = "mid";
              builder = _: id: { "mid-${id}".decls.at = id; };
            };
          } "top")
        ];
        kindById = {
          a = "top";
          b = "top";
        };
        decls = {
          a = { };
          b = { };
        };
      }
    );
in
{
  inherit
    run
    nested
    grown
    same
    equal
    own
    failing
    broken
    chain
    toHost
    exported
    ;
  # `parseParent` places `backup` under `parent`, and an `nta` child under its host.
  toGrown = parent: {
    parseParent =
      id:
      if id == "backup" then
        parent
      else if id == parent then
        "db"
      else
        null;
  };
  grownChild = genScope.mintNtaId {
    host = "db";
    name = "grow";
    group = "g";
    key = "k";
  };
  # Every `backup` record the listing carries, by id.
  listed =
    ev:
    builtins.listToAttrs (
      map (name: {
        inherit name;
        value = ev.allNodes.${name}.decls.at;
      }) (builtins.filter (id: builtins.substring 0 6 id == "backup") ev.allNodeIds)
    );
  # A circular attribute, so its reads run inside an open round.
  round = body: {
    up = genScope.circular {
      carrier = {
        bottom = [ ];
        leq = a: b: builtins.all (x: builtins.elem x b) a;
        height = 9;
        quotient = false;
      };
    } (self: _: _: [ (body self) ]);
  };
  declares =
    relation:
    genGraph.mkDeclaredEdges (builtins.mapAttrs (_: map (genGraph.mkNodeRef (_: true))) relation);
}
