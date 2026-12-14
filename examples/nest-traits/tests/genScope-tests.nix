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
  genScope-tests =
    let
      mockNixos = _select: modules: {
        _type = "nixos";
        modules = modules;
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
          needs = [ nginx ];
          neededBy = [ ];
          synth = [ ];
          class = { };
        };
        nginx = {
          name = "nginx";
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
    in
    {
      test-basic-output = {
        expr =
          let
            result = nest.evalNest {
              inherit traits;
              rules = [
                {
                  is = traits.host;
                  nixos = {
                    networking.hostName = "test";
                  };
                }
              ];
              igloo = {
                is = [ "host" ];
              };
            };
          in
          result ? outputs && result.outputs ? igloo;
        expected = true;
      };

      test-by-class = {
        expr =
          let
            result = nest.evalNest {
              inherit traits;
              rules = [
                {
                  is = traits.host;
                  nixos = {
                    networking.hostName = "test";
                  };
                }
              ];
              igloo = {
                is = [ "host" ];
              };
            };
          in
          result ? byClass && result.byClass ? nixos;
        expected = true;
      };

      test-rule-matching = {
        expr =
          let
            result = nest.evalNest {
              inherit traits;
              rules = [
                {
                  is = traits.server;
                  nixos = {
                    services.nginx.enable = true;
                  };
                }
              ];
              web-1 = {
                is = [
                  "host"
                  "server"
                ];
              };
              db-1 = {
                is = [ "host" ];
              };
            };
          in
          {
            web1HasModules = builtins.length (result.outputs.web-1.modules or [ ]) > 0;
            db1NoExtra = builtins.length (result.outputs.db-1.modules or [ ]) == 0;
          };
        expected = {
          web1HasModules = true;
          db1NoExtra = true;
        };
      };

      test-namespace-inheritance-in-pipeline = {
        expr =
          let
            result = nest.evalNest {
              inherit traits;
              rules = [
                {
                  is = traits.host;
                  nixos = { };
                }
              ];
              prod = {
                env = "production";
                web-1 = {
                  is = [ "host" ];
                };
              };
            };
          in
          result ? outputs && result.outputs ? web-1;
        expected = true;
      };

      test-needs-expansion-in-pipeline = {
        expr =
          let
            result = nest.evalNest {
              inherit traits;
              rules = [
                {
                  is = traits.nginx;
                  nixos = {
                    services.nginx.enable = true;
                  };
                }
              ];
              web-1 = {
                is = [
                  "host"
                  "server"
                ];
              };
            };
          in
          builtins.length (result.outputs.web-1.modules or [ ]) > 0;
        expected = true;
      };

      test-neededby-in-pipeline = {
        expr =
          let
            result = nest.evalNest {
              inherit traits;
              rules = [
                {
                  is = traits.monitoring;
                  nixos = {
                    services.monitoring.enable = true;
                  };
                }
              ];
              web-1 = {
                is = [
                  "host"
                  "server"
                ];
              };
            };
          in
          builtins.length (result.outputs.web-1.modules or [ ]) > 0;
        expected = true;
      };

      test-multiple-rules-collect-as-list = {
        expr =
          let
            result = nest.evalNest {
              inherit traits;
              rules = [
                {
                  is = traits.host;
                  nixos = {
                    a = 1;
                  };
                }
                {
                  is = traits.host;
                  nixos = {
                    b = 2;
                  };
                }
              ];
              igloo = {
                is = [ "host" ];
              };
            };
          in
          builtins.length (result.outputs.igloo.modules or [ ]);
        expected = 2;
      };

      test-has-selector-in-rule = {
        expr =
          let
            result = nest.evalNest {
              inherit traits;
              rules = [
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
                  is = traits.host;
                  nixos = { };
                }
              ];
              igloo = {
                is = [ "host" ];
                users.tux = {
                  is = [
                    "user"
                    "admin"
                  ];
                };
              };
              axon = {
                is = [ "host" ];
              };
            };
            iglooMods = builtins.length (result.outputs.igloo.modules or [ ]);
            axonMods = builtins.length (result.outputs.axon.modules or [ ]);
          in
          {
            iglooHasSudo = iglooMods == 2;
            axonNoSudo = axonMods == 1;
          };
        expected = {
          iglooHasSudo = true;
          axonNoSudo = true;
        };
      };

      test-child-contributions-bubble-up = {
        expr =
          let
            userBubbleT = {
              name = "user";
              class.homeManager = _select: modules: {
                nixos = modules;
              };
              needs = [ ];
              neededBy = [ ];
              synth = [ ];
            };
            result = nest.evalNest {
              traits = traits // {
                user = userBubbleT;
              };
              rules = [
                {
                  is = traits.host;
                  nixos = {
                    networking.hostName = "igloo";
                  };
                }
                {
                  is = userBubbleT;
                  homeManager = {
                    users.tux.shell = "/bin/zsh";
                  };
                }
              ];
              igloo = {
                is = [ "host" ];
                users.tux = {
                  is = [ userBubbleT ];
                };
              };
            };
          in
          {
            rootOnly = builtins.attrNames result.outputs == [ "igloo" ];
            hasUserConfig = builtins.any (m: m ? users) (result.outputs.igloo.modules or [ ]);
          };
        expected = {
          rootOnly = true;
          hasUserConfig = true;
        };
      };

      test-rule-synth = {
        expr =
          let
            result = nest.evalNest {
              inherit traits;
              rules = [
                {
                  is = traits.host;
                  synth = {
                    node.derived = "computed";
                  };
                }
                {
                  is = traits.host;
                  nixos = { };
                }
              ];
              igloo = {
                is = [ "host" ];
              };
            };
            node = builtins.head (builtins.filter (n: n.name == "igloo") result._nodes);
          in
          node.derived or null;
        expected = "computed";
      };
    };
}
