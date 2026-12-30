# One id spawned by two hosts is refused by name, naming both, at every read that can see it. The
# served programs beside these are `tests/one-id-two-hosts.nix`.
{
  genScope,
  genPreludeLib,
  genGraph,
  ...
}:
let
  H = import ./_helpers.nix { inherit genScope genPreludeLib; };
  F = import ../tests/_fixtures/one-id-two-hosts.nix { inherit genScope genGraph; };
  inherit (F) run nested grown;
  clash = a: b: id: expr: {
    inherit expr;
    expectedError = {
      type = "ThrownError";
      msg = H.exactly "gen-scope: hosts '${a}' and '${b}' each spawn a child '${id}'. A spawned key is the child's id in the whole scope, so this is one id naming two nodes, and a read by id could answer only one of them. Write the key as `\"${id}@\${id}\"` in the builder and pass the exported `parseParent` to the evaluation. If one shared node was meant, register it in the scope and select it through `children`.";
    };
  };
  undecided = host: expr: {
    inherit expr;
    expectedError = {
      type = "ThrownError";
      msg = H.exactly "gen-scope: names of host '${host}' spawn 'job' cannot be known. Supply parseParent.";
    };
  };
  failingAt =
    host:
    run {
      hosts = [
        "db"
        host
      ];
      builder = _: id: if id == host then throw "a failing builder" else F.own null id;
    };
  dbWeb = clash "db" "web" "backup";
  bare = run { builder = F.same; };
  named =
    host:
    run {
      builder = F.same;
      opts = F.toHost host;
    };
in
{
  config.flake.testsError.one-id-two-hosts-refusals = {
    test-the-listing-without-a-parseParent = dbWeb bare.allNodeIds;
    test-the-listing-where-parseParent-names-the-first-host = dbWeb (named "db").allNodeIds;
    test-the-listing-where-parseParent-names-the-second-host = dbWeb (named "web").allNodeIds;
    test-the-listing-with-the-hosts-in-the-other-order =
      dbWeb
        (run {
          hosts = [
            "web"
            "db"
          ];
          builder = F.same;
        }).allNodeIds;
    # Names alone: forcing the records would look the id up, and the lookup refuses too.
    test-the-node-map = dbWeb (builtins.attrNames bare.allNodes);
    test-the-nodes-of-a-kind = dbWeb (builtins.attrNames (bare.nodesOfKind "job"));
    # Two hosts are two parents, so equal records are still two nodes.
    test-equal-records = dbWeb (run { builder = F.equal; }).allNodeIds;

    test-a-lookup-without-a-parseParent = dbWeb (bare.get "backup" "at");
    test-a-record-read-without-a-parseParent = dbWeb (bare.node "backup");
    test-a-lookup-inside-a-round = clash "mid-a" "mid-b" "x" (
      (nested (_: "x") { } (F.round (self: (self.node "x").decls.at))).get "a" "up"
    );
    test-a-builders-read-of-a-shared-id = dbWeb (
      (run {
        hosts = [
          "db"
          "web"
          "zoo"
        ];
        builder =
          handle: id:
          if id == "zoo" then { copy.decls.at = (handle.node "backup").decls.at; } else F.same null id;
      }).get
        "copy"
        "at"
    );

    # The host `parseParent` does not name lost its child on every read of its children.
    test-the-other-hosts-child-ids = dbWeb (genScope.childrenIds (named "db") "web");
    test-the-other-hosts-child-records = dbWeb (genScope.children (named "db") "web");
    test-the-other-hosts-descendants = dbWeb (genScope.descendants (named "db") "web");
    test-the-other-hosts-subtree = dbWeb (builtins.attrNames ((named "db").subtreeOf "web"));
    test-the-other-hosts-channel = dbWeb ((named "db").get "web" "derived-children");
    test-the-first-hosts-child-ids-where-the-second-is-named = dbWeb (
      genScope.childrenIds (named "web") "db"
    );
    test-an-armed-body-reading-the-other-hosts-child-ids = dbWeb (
      (run {
        builder = F.same;
        opts = F.toHost "db" // {
          declaredDependencies = F.declares { };
        };
        attrs.kids = self: id: genScope.childrenIds self id;
      }).get
        "web"
        "kids"
    );
    test-the-debug-evaluator = dbWeb (
      genScope.childrenIds (run {
        builder = F.same;
        opts = F.toHost "db";
        evalWith = genScope.evalDebug;
      }) "web"
    );

    # A proven clash is named even where a third host's names are unknown.
    test-a-clash-beside-a-failing-builder = dbWeb (
      (run {
        hosts = [
          "db"
          "web"
          "zeta"
        ];
        builder = _: id: if id == "zeta" then throw "zeta's builder failed" else F.same null id;
      }).get
        "backup"
        "at"
    );
    # An unplaced read cannot justify the name the reader itself claims.
    test-a-host-that-claims-the-id-it-read = undecided "zeta" (
      (run {
        hosts = [
          "db"
          "zeta"
        ];
        builder =
          handle: id:
          if id == "zeta" then
            { ${if (handle.node "backup").decls.at == "db nightly" then "backup" else "other"} = { }; }
          else
            F.same null id;
      }).get
        "backup"
        "at"
    );
    # Names that cannot be known are said to be unknown, never a clash, whichever host sorts first.
    test-a-later-host-whose-builder-fails = undecided "zeta" ((failingAt "zeta").get "backup@db" "at");
    test-an-earlier-host-whose-builder-fails = undecided "aeta" (
      (failingAt "aeta").get "backup@db" "at"
    );
    test-an-id-no-known-host-spawns = undecided "zeta" ((failingAt "zeta").get "nobody" "at");
    # Its names wait on an id nobody spawns: unknown, by name, and not an endless read.
    test-a-builder-that-names-a-child-after-an-absent-one = undecided "zeta" (
      (run {
        hosts = [
          "db"
          "zeta"
        ];
        builder =
          handle: id:
          if id == "zeta" then { "copy of ${(handle.node "nobody").decls.at}" = { }; } else F.own null id;
      }).get
        "backup@db"
        "at"
    );
    test-an-id-nobody-spawns = {
      expr = (run { builder = F.own; }).get "nobody" "at";
      expectedError = {
        type = "ThrownError";
        msg = H.exactly "gen-scope: node 'nobody' not reachable from roots";
      };
    };

    test-two-levels-down = clash "mid-a" "mid-b" "x" (nested (_: "x") { } { }).allNodeIds;
    test-two-levels-down-where-parseParent-names-one = clash "mid-a" "mid-b" "x" (
      genScope.childrenIds (nested (_: "x") {
        parseParent =
          id:
          {
            x = "mid-a";
            mid-a = "a";
            mid-b = "b";
          }
          .${id} or null;
      } { }) "mid-b"
    );
    test-the-hosts-child-ids-where-parseParent-names-an-nta-child = clash "db" F.grownChild "backup" (
      genScope.childrenIds (run (grown F.same (F.toGrown F.grownChild))) "db"
    );
    test-the-hosts-child-ids-where-parseParent-names-a-candidate = clash "db" F.grownChild "backup" (
      genScope.childrenIds (run (
        grown F.same (F.toGrown F.grownChild)
        // {
          hostExtra.nta.grow =
            _: id:
            if id == "db" then
              {
                g = genScope.mkCandidates {
                  members.k = [
                    {
                      attr = "defs";
                      def = 0;
                      at = [ "x" ];
                    }
                  ];
                };
              }
            else
              { };
        }
      )) "db"
    );
    test-the-debug-evaluator-where-parseParent-names-an-nta-child = clash "db" F.grownChild "backup" (
      genScope.childrenIds (run (
        grown F.same (F.toGrown F.grownChild) // { evalWith = genScope.evalDebug; }
      )) "db"
    );
    test-a-second-host-an-nta-grew =
      clash "db" F.grownChild "backup"
        (run (grown F.same { })).allNodeIds;
  };
}
