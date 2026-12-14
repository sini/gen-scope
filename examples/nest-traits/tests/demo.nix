{
  lib,
  genScope,
  nest,
  genSchema,
  aspects,
  genAlgebra,
  genGraph,
}:
{
  demo =
    let
      mockNixos = _select: modules: {
        _type = "nixos";
        inherit modules;
      };
      mockHm = _select: modules: {
        homeManager = modules;
      };
      traits = rec {
        host = {
          name = "host";
          class.nixos = mockNixos;
          needs = [ ];
          neededBy = [ ];
          synth = [ ];
        };
        user = {
          name = "user";
          class.homeManager = mockHm;
          needs = [ ];
          neededBy = [ ];
          synth = [ ];
        };
        server = {
          name = "server";
          needs = [ ssh ];
          neededBy = [ ];
          synth = [ ];
          class = { };
        };
        lb = {
          name = "lb";
          needs = [ ];
          neededBy = [ ];
          synth = [ ];
          class = { };
        };
        web = {
          name = "web";
          needs = [ ];
          neededBy = [ ];
          synth = [ ];
          class = { };
        };
        ssh = {
          name = "ssh";
          needs = [ ];
          neededBy = [ ];
          synth = [ ];
          class = { };
        };
        admin = {
          name = "admin";
          needs = [ ];
          neededBy = [ ];
          synth = [ ];
          class = { };
        };
        monitoring = {
          name = "monitoring";
          neededBy = [ server ];
          needs = [ ];
          synth = [ ];
          class = { };
        };
      };
      sel = nest.selectors;
      result = nest.evalNest {
        inherit traits;
        rules = [
          {
            is = traits.host;
            nixos = {
              boot.loader.grub.enable = true;
            };
          }
          {
            is = traits.server;
            nixos = {
              services.openssh.enable = true;
            };
          }
          {
            is = traits.lb;
            nixos =
              { select, ... }:
              {
                services.haproxy.backends = map (w: w.name) (select traits.web);
              };
          }
          {
            is = [
              traits.host
              (sel.has traits.admin)
            ];
            nixos = {
              security.sudo.enable = true;
            };
          }
          {
            is = traits.user;
            homeManager = {
              programs.git.enable = true;
            };
          }
        ];
        prod = {
          env = "production";
          lb = {
            is = [
              "host"
              "lb"
              "server"
            ];
          };
          web-1 = {
            is = [
              "host"
              "web"
              "server"
            ];
            users.alice = {
              is = [
                "user"
                "admin"
              ];
            };
          };
          web-2 = {
            is = [
              "host"
              "web"
              "server"
            ];
            users.bob = {
              is = [ "user" ];
            };
          };
        };
      };
    in
    {
      test-all-hosts-in-outputs = {
        expr = builtins.sort builtins.lessThan (builtins.attrNames result.outputs);
        expected = [
          "lb"
          "web-1"
          "web-2"
        ];
      };
      test-by-class-nixos = {
        expr = builtins.sort builtins.lessThan (builtins.attrNames (result.byClass.nixos or { }));
        expected = [
          "lb"
          "web-1"
          "web-2"
        ];
      };
      test-host-has-boot-config = {
        expr = builtins.any (m: m ? boot) (result.outputs.lb.modules or [ ]);
        expected = true;
      };
      test-server-has-ssh = {
        expr = builtins.any (m: m ? services && m.services ? openssh) (result.outputs.web-1.modules or [ ]);
        expected = true;
      };
      test-lb-has-haproxy-with-backends = {
        expr =
          let
            haproxyMods = builtins.filter (m: m ? services && m.services ? haproxy) (
              result.outputs.lb.modules or [ ]
            );
          in
          builtins.length haproxyMods > 0;
        expected = true;
      };
      test-web1-has-sudo = {
        expr = builtins.any (m: m ? security && m.security ? sudo) (result.outputs.web-1.modules or [ ]);
        expected = true;
      };
      test-web2-no-sudo = {
        expr = builtins.any (m: m ? security && m.security ? sudo) (result.outputs.web-2.modules or [ ]);
        expected = false;
      };
      test-neededby-monitoring-injected = {
        expr =
          let
            web1nodes = builtins.filter (n: n.name == "web-1") (result._nodes or [ ]);
            web1 = builtins.head web1nodes;
          in
          builtins.any (t: t.name == "monitoring") (web1.is or [ ]);
        expected = true;
      };
      test-users-are-child-nodes = {
        expr =
          let
            aliceNodes = builtins.filter (n: n.name == "alice") (result._nodes or [ ]);
          in
          builtins.length aliceNodes > 0 && !(result.outputs ? alice);
        expected = true;
      };
    };
}
