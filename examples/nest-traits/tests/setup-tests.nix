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
  setup-tests = {
    test-trait-kind-has-options = {
      expr = nest.traitKind ? options;
      expected = true;
    };

    test-mk-rules-type = {
      expr =
        let
          rulesType = nest.mkRulesType { };
        in
        rulesType ? name;
      expected = true;
    };

    test-eval-nest-modules = {
      expr =
        let
          result = nest.evalNestModules {
            modules = [ ];
          };
        in
        result ? schema && result ? rules;
      expected = true;
    };

    test-eval-nest-modules-with-schema = {
      expr =
        let
          result = nest.evalNestModules {
            modules = [
              {
                schema.host = {
                  class = {
                    nixos = _: _: null;
                  };
                };
              }
            ];
          };
        in
        result.schema ? host;
      expected = true;
    };

    test-needs-selector-resolution = {
      expr =
        let
          result = nest.evalNestModules {
            modules = [
              (
                { config, ... }:
                {
                  config.traits.ssh = {
                    category = "security";
                  };
                  config.traits.firewall = {
                    category = "security";
                  };
                  config.traits.nginx = {
                    category = "web";
                  };
                  config.traits.server = {
                    needs = [
                      (nest.selectors.attrs { category = "security"; })
                    ];
                  };
                }
              )
            ];
          };
        in
        builtins.sort builtins.lessThan (map (t: t.name) result.traits.server.needs);
      expected = [
        "firewall"
        "ssh"
      ];
    };

    test-neededby-selector-resolution = {
      expr =
        let
          result = nest.evalNestModules {
            modules = [
              (
                { config, ... }:
                {
                  config.traits.host = {
                    class.nixos = _: _: null;
                  };
                  config.traits.server = { };
                  config.traits.monitoring = {
                    neededBy = [ "server" ];
                  };
                }
              )
            ];
          };
        in
        builtins.length result.traits.monitoring.neededBy > 0
        && (builtins.head result.traits.monitoring.neededBy).name == "server";
      expected = true;
    };

    test-setof-dedup = {
      expr =
        let
          result = nest.evalNestModules {
            modules = [
              (
                { config, ... }:
                {
                  config.traits.ssh = {
                    category = "security";
                  };
                  config.traits.server = {
                    needs = [
                      "ssh"
                      (nest.selectors.attrs { category = "security"; })
                    ];
                  };
                }
              )
            ];
          };
        in
        builtins.length result.traits.server.needs;
      expected = 1;
    };

    test-trait-attrs-matchable = {
      expr =
        let
          result = nest.evalNestModules {
            modules = [
              (
                { config, ... }:
                {
                  config.traits.ssh = {
                    category = "security";
                    port = 22;
                  };
                  config.traits.http = {
                    category = "web";
                    port = 80;
                  };
                  config.traits.server = {
                    needs = [
                      (nest.selectors.attrs { category = "security"; })
                    ];
                  };
                }
              )
            ];
          };
        in
        map (t: t.name) result.traits.server.needs;
      expected = [ "ssh" ];
    };

    test-self-need-validator = {
      expr =
        let
          result = nest.evalNestModules {
            modules = [
              (
                { config, ... }:
                {
                  config.traits.loop = {
                    needs = [ "loop" ];
                  };
                }
              )
            ];
          };
          ok = builtins.tryEval (builtins.deepSeq result.traits result);
        in
        ok.success;
      expected = false;
    };

    test-self-neededby-validator = {
      expr =
        let
          result = nest.evalNestModules {
            modules = [
              (
                { config, ... }:
                {
                  config.traits.loop = {
                    neededBy = [ "loop" ];
                  };
                }
              )
            ];
          };
          ok = builtins.tryEval (builtins.deepSeq result.traits result);
        in
        ok.success;
      expected = false;
    };

    test-nested-trait-structural-selector = {
      expr =
        let
          result = nest.evalNestModules {
            modules = [
              (
                { config, ... }:
                {
                  config.traits.web = { };
                  config.traits.api = { };
                  config.traits.server = {
                    needs = [
                      (nest.selectors.attrs { category = "frontend"; })
                    ];
                    category = "backend";
                  };
                  config.traits.nginx = {
                    category = "frontend";
                  };
                  config.traits.caddy = {
                    category = "frontend";
                  };
                }
              )
            ];
          };
        in
        builtins.sort builtins.lessThan (map (t: t.name) result.traits.server.needs);
      expected = [
        "caddy"
        "nginx"
      ];
    };

    test-refinement-rejects-underscore-name = {
      expr =
        let
          result = nest.evalNestModules {
            modules = [
              (
                { config, ... }:
                {
                  config.traits._internal = { };
                }
              )
            ];
          };
          ok = builtins.tryEval (builtins.deepSeq result.traits result);
        in
        ok.success;
      expected = false;
    };

    test-refinement-allows-normal-name = {
      expr =
        let
          result = nest.evalNestModules {
            modules = [
              (
                { config, ... }:
                {
                  config.traits.server = { };
                }
              )
            ];
          };
          ok = builtins.tryEval (builtins.deepSeq result.traits result);
        in
        ok.success;
      expected = true;
    };
  };
}
