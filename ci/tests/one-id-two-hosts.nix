# One id spawned by two hosts: what stays served beside the refusals of
# `tests-error/one-id-two-hosts.nix`, and the reads that cannot see the clash.
{ genScope, genGraph, ... }:
let
  F = import ./_fixtures/one-id-two-hosts.nix { inherit genScope genGraph; };
  inherit (F) run nested grown;
  both = {
    "backup@db" = "db nightly";
    "backup@web" = "web nightly";
  };
  three = [
    "db"
    "web"
    "zeta"
  ];
  gather = ev: genScope.collectionAttr { } "children" (e: id: [ (e.get id "at") ]) ev;
in
{
  flake.tests.one-id-two-hosts = {
    # The advice the refusal gives, followed: a key that names its host, and the exported `parseParent`.
    test-the-advice-lists-and-answers-both-records = {
      expr =
        let
          ev = run {
            builder = F.own;
            opts = F.exported;
          };
        in
        {
          listed = F.listed ev;
          byId = map (id: ev.get id "at") [
            "backup@db"
            "backup@web"
          ];
        };
      expected = {
        listed = both;
        byId = [
          "db nightly"
          "web nightly"
        ];
      };
    };
    # Its other half: one shared node, registered once and selected by both hosts, is one node.
    test-a-registered-node-two-hosts-select-is-one-node = {
      expr =
        (run {
          builder = _: _: { };
          shared = [ "backup" ];
          attrs.children = self: id: if id == "backup" then { } else { backup = self.node "backup"; };
        }).allNodeIds;
      expected = [
        "db"
        "backup"
        "web"
      ];
    };
    test-unique-ids-are-unmoved-without-a-parseParent = {
      expr =
        let
          ev = run { builder = F.own; };
        in
        {
          listed = F.listed ev;
          byId = ev.get "backup@web" "at";
          subtree = builtins.attrNames (ev.subtreeOf "web");
          gather = gather ev "web";
        };
      expected = {
        listed = both;
        byId = "web nightly";
        subtree = [
          "backup@web"
          "web"
        ];
        gather = [ "web nightly" ];
      };
    };
    # One host reached twice, as a root and as a selected child, spawned its child once.
    test-one-host-reached-twice-is-no-clash = {
      expr = F.listed (run {
        builder = F.own;
        attrs.children = self: id: if id == "db" then { web = self.node "web"; } else { };
      });
      expected = both;
    };
    test-one-id-in-two-evaluations-is-no-clash = {
      expr =
        map
          (
            host:
            F.listed (run {
              hosts = [ host ];
              builder = F.same;
            })
          )
          [
            "db"
            "web"
          ];
      expected = [
        { backup = "db nightly"; }
        { backup = "web nightly"; }
      ];
    };
    # A parent that did not spawn the id is the lookup's refusal, on both evaluators.
    test-a-parent-that-did-not-spawn-the-id-is-no-clash = {
      expr =
        map
          (
            evalWith:
            map
              (
                parent:
                genScope.childrenIds (run {
                  hosts = [
                    "db"
                    "idle"
                  ];
                  builder = _: id: if id == "db" then F.same null id else { };
                  opts = F.toHost parent;
                  inherit evalWith;
                }) "db"
              )
              [
                "nowhere"
                "idle"
              ]
          )
          [
            genScope.eval
            genScope.evalDebug
          ];
      expected = [
        [
          [ "backup" ]
          [ "backup" ]
        ]
        [
          [ "backup" ]
          [ "backup" ]
        ]
      ];
    };
    # A parent in the `nta` space is tested for: no such key, group, name or host is no clash.
    test-an-nta-parent-that-does-not-exist-is-no-clash = {
      expr =
        map
          (
            evalWith:
            map
              (
                at:
                builtins.head (
                  genScope.childrenIds (run (
                    grown F.same (
                      F.toGrown (
                        genScope.mintNtaId (
                          {
                            host = "db";
                            name = "grow";
                            group = "g";
                            key = "k";
                          }
                          // at
                        )
                      )
                    )
                    // {
                      inherit evalWith;
                    }
                  )) "db"
                )
              )
              [
                { key = "absent"; }
                { group = "absent"; }
                { name = "absent"; }
                { host = "absent"; }
              ]
          )
          [
            genScope.eval
            genScope.evalDebug
          ];
      expected = [
        [
          "backup"
          "backup"
          "backup"
          "backup"
        ]
        [
          "backup"
          "backup"
          "backup"
          "backup"
        ]
      ];
    };
    test-debug-answers-unique-ids-and-the-named-host = {
      expr =
        let
          at =
            builder: opts:
            run {
              inherit builder opts;
              evalWith = genScope.evalDebug;
            };
        in
        {
          unique = genScope.childrenIds (at F.own F.exported) "web";
          named = genScope.childrenIds (at F.same (F.toHost "db")) "db";
          byId = (at F.same (F.toHost "db")).get "backup" "at";
        };
      expected = {
        unique = [ "backup@web" ];
        named = [ "backup" ];
        byId = "db nightly";
      };
    };

    # ── reads that do not ask for an unrelated host ──
    test-a-subtree-does-not-run-an-unrelated-failing-builder = {
      expr =
        let
          ev = run {
            hosts = three;
            builder = F.failing;
          };
        in
        {
          subtree = builtins.attrNames (ev.subtreeOf "db");
          children = genScope.childrenIds ev "db";
        };
      expected = {
        subtree = [
          "backup@db"
          "db"
        ];
        children = [ "backup@db" ];
      };
    };
    # The names of a host whose record or result is broken are known, wherever the host sorts.
    test-a-host-whose-names-are-known-stops-no-lookup = {
      expr =
        map
          (
            host:
            builtins.mapAttrs (
              _: broken:
              (run {
                hosts = [
                  "db"
                  host
                ];
                builder = _: id: if id == "db" then F.own null id else broken id;
              }).get
                "backup@db"
                "at"
            ) F.broken
          )
          [
            "aeta"
            "zeta"
          ];
      expected =
        let
          all = builtins.mapAttrs (_: _: "db nightly") F.broken;
        in
        [
          all
          all
        ];
    };
    # Three readers in a row, sorting so that each is met before the one it reads.
    test-builders-that-read-placed-children-answer-in-any-order = {
      expr =
        map
          (
            readers:
            let
              ev = F.chain readers;
            in
            [
              (ev.get "backup@db" "at")
              (ev.get "seen x by ${builtins.elemAt readers 2}" "at")
            ]
          )
          [
            [
              "e"
              "f"
              "g"
            ]
            [
              "g"
              "f"
              "e"
            ]
            [
              "f"
              "a"
              "e"
            ]
          ];
      expected = [
        [
          "db nightly"
          "g"
        ]
        [
          "db nightly"
          "e"
        ]
        [
          "db nightly"
          "e"
        ]
      ];
    };
    # The read names the parent: the child's own attributes, and the ids below it, ask no other host.
    test-a-child-read-through-its-host-asks-no-other-host = {
      expr =
        let
          ev = run {
            hosts = three;
            builder = F.failing;
            attrs = {
              kids = self: id: self._childOrder id;
              jobs = self: id: map (c: c._eval.at) (builtins.attrValues (genScope.children self id));
            };
          };
          child = (ev.get "db" "derived-children")."backup@db";
        in
        {
          inherit (child._eval) at kids;
          jobs = ev.get "db" "jobs";
          subtree = (ev.subtreeOf "db")."backup@db"._eval.at;
        };
      expected = {
        at = "db nightly";
        kids = [ ];
        jobs = [ "db nightly" ];
        subtree = "db nightly";
      };
    };
    test-each-hosts-subtree-carries-its-own-child = {
      expr = map (id: ((run { builder = F.same; }).subtreeOf id).backup._eval.at) [
        "db"
        "web"
      ];
      expected = [
        "db nightly"
        "web nightly"
      ];
    };
    # An `nta` builder that looks a spawned id up is answered: the lookup grows nothing to decide it.
    test-a-lookup-grows-no-host = {
      expr =
        let
          grows =
            grow:
            (run (
              grown F.own { }
              // {
                hostExtra.nta = { inherit grow; };
              }
            )).get
              "backup@db"
              "at";
          k = [
            {
              attr = "defs";
              def = 0;
              at = [ "x" ];
            }
          ];
        in
        [
          (grows (
            self: id: if id == "db" && self.get "backup@db" "at" != "" then { g = { inherit k; }; } else { }
          ))
          (grows (_: _: { g = { inherit k; }; }))
        ];
      expected = [
        "db nightly"
        "db nightly"
      ];
    };
    # The parent parser places the two children the builders read, including the one below the grown host.
    test-a-builder-reads-the-child-of-a-host-an-nta-grew = {
      expr =
        let
          below = genScope.mintNtaId {
            host = "n";
            name = "grow";
            group = "g";
            key = "k";
          };
          ev = run (
            grown (
              handle: id:
              if id == "z" then
                { "copy of ${(handle.node "backup@${below}").decls.at}".decls.at = "z"; }
              else if id == "m" then
                { "copy of ${(handle.node "backup@db").decls.at}" = { }; }
              else
                F.own null id
            ) { }
            // {
              opts = F.exported;
              hosts = [
                "db"
                "m"
                "n"
                "z"
              ];
              hostExtra.nta.grow =
                _: id:
                if id == "n" then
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
            }
          );
        in
        [
          (ev.get "backup@db" "at")
          (ev.get "copy of ${below} nightly" "at")
        ];
      expected = [
        "db nightly"
        "z"
      ];
    };
    test-a-host-an-nta-grew-answers-its-own-child-by-id = {
      expr = (run (grown F.own { })).get "backup@${F.grownChild}" "at";
      expected = "${F.grownChild} nightly";
    };
    test-a-lookup-with-a-parseParent-does-not-run-an-unrelated-failing-builder = {
      expr =
        (run {
          hosts = three;
          builder = F.failing;
          opts = F.exported;
        }).get
          "backup@db"
          "at";
      expected = "db nightly";
    };
    test-child-ids-force-no-child-record = {
      expr = genScope.childrenIds (run {
        builder = _: id: { "backup@${id}" = throw "a record nothing asked for"; };
        opts = F.exported;
      }) "db";
      expected = [ "backup@db" ];
    };
    # A `children` body that looks a spawned node up while another host's channel is searched.
    test-a-lookup-from-a-children-body-still-answers = {
      expr =
        let
          ev = nested (id: "leaf@${id}") { } {
            children = self: id: if id == "b" && (self.node "mid-a").decls.at == "a" then { } else { };
          };
        in
        ev.get "leaf@mid-b" "at";
      expected = "mid-b";
    };
    test-a-builder-reads-another-hosts-spawned-node = {
      expr =
        (run {
          hosts = [
            "db"
            "zoo"
          ];
          builder =
            handle: id:
            if id == "zoo" then { copy.decls.at = (handle.node "backup@db").decls.at; } else F.own null id;
        }).get
          "copy"
          "at";
      expected = "db nightly";
    };
    test-a-lookup-inside-a-round-answers-a-unique-id = {
      expr =
        (nested (id: "leaf@${id}") { } (F.round (self: (self.node "leaf@mid-a").decls.at))).get "a"
          "up";
      expected = [ "mid-a" ];
    };
    test-a-host-an-nta-grew-lists-its-own-child = {
      expr = F.listed (run (grown F.own { }));
      expected = {
        "backup@db" = "db nightly";
        "backup@${F.grownChild}" = "${F.grownChild} nightly";
      };
    };
    test-an-armed-body-reads-the-named-hosts-children = {
      expr =
        (run {
          builder = F.same;
          opts = F.toHost "db" // {
            declaredDependencies = F.declares { };
          };
          attrs.kids = self: id: genScope.childrenIds self id;
        }).get
          "db"
          "kids";
      expected = [ "backup" ];
    };
    test-an-armed-nested-host-spawns = {
      expr =
        (nested (id: "leaf@${id}") { declaredDependencies = F.declares { }; } { }).get "leaf@mid-b"
          "at";
      expected = "mid-b";
    };

    # ── THE STATED LIMITS: a read that cannot see the other host answers the one it was sent to ──
    test-limit-a-lookup-answers-the-host-parseParent-names = {
      expr =
        map
          (
            host:
            (run {
              builder = F.same;
              opts = F.toHost host;
            }).get
              "backup"
              "at"
          )
          [
            "db"
            "web"
          ];
      expected = [
        "db nightly"
        "web nightly"
      ];
    };
    # Each host holds one id the other is named for: a lookup asks after its own id alone.
    test-limit-a-lookup-asks-after-no-other-id = {
      expr =
        map
          (
            evalWith:
            (run {
              builder = _: id: {
                backup.decls.at = "${id} nightly";
                restore.decls.at = "${id} weekly";
              };
              opts.parseParent =
                id:
                {
                  backup = "db";
                  restore = "web";
                }
                .${id} or null;
              inherit evalWith;
            }).get
              "backup"
              "at"
          )
          [
            genScope.eval
            genScope.evalDebug
          ];
      expected = [
        "db nightly"
        "db nightly"
      ];
    };
    test-limit-a-lookup-does-not-see-a-host-an-nta-grew = {
      expr =
        let
          ev = run (grown F.same { });
        in
        map (id: ev.get id "at") (genScope.childrenIds ev F.grownChild);
      expected = [ "db nightly" ];
    };
  };
}
