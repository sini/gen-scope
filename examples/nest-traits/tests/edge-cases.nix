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
  edge-cases =
    let
      mockNixos = _select: modules: {
        _type = "nixos";
        inherit modules;
      };
      hostT = {
        name = "host";
        class.nixos = mockNixos;
        needs = [ ];
        neededBy = [ ];
        synth = [ ];
      };
      markerT = {
        name = "marker";
        needs = [ ];
        neededBy = [ ];
        synth = [ ];
        class = { };
      };
    in
    {
      test-empty-dom = {
        expr =
          let
            result = nest.evalNest {
              traits = { };
              rules = [ ];
            };
          in
          result.outputs == { } && result.byClass == { };
        expected = true;
      };
      test-node-without-entity-trait-skipped = {
        expr =
          let
            result = nest.evalNest {
              traits = {
                marker = markerT;
              };
              rules = [ ];
              node = {
                is = [ markerT ];
              };
            };
          in
          result.outputs;
        expected = { };
      };
      test-css-string-selector-in-rule = {
        expr =
          let
            result = nest.evalNest {
              traits = {
                host = hostT;
              };
              rules = [
                {
                  is = "#igloo";
                  nixos = {
                    matched = true;
                  };
                }
              ];
              igloo = {
                is = [ hostT ];
              };
              axon = {
                is = [ hostT ];
              };
            };
          in
          {
            iglooMatched = builtins.length (result.outputs.igloo.modules or [ ]) > 0;
            axonNotMatched = builtins.length (result.outputs.axon.modules or [ ]) == 0;
          };
        expected = {
          iglooMatched = true;
          axonNotMatched = true;
        };
      };
      test-deep-namespace-nesting = {
        expr =
          let
            result = nest.evalNest {
              traits = {
                host = hostT;
              };
              rules = [
                {
                  is = hostT;
                  nixos = { };
                }
              ];
              dc1 = {
                region = "us";
                az = {
                  zone = "a";
                  prod = {
                    env = "prod";
                    web-1 = {
                      is = [ hostT ];
                    };
                  };
                };
              };
            };
          in
          result ? outputs && result.outputs ? web-1;
        expected = true;
      };
      test-multiple-nodes-same-level = {
        expr =
          let
            result = nest.evalNest {
              traits = {
                host = hostT;
              };
              rules = [
                {
                  is = hostT;
                  nixos = { };
                }
              ];
              a = {
                is = [ hostT ];
              };
              b = {
                is = [ hostT ];
              };
              c = {
                is = [ hostT ];
              };
            };
          in
          builtins.length (builtins.attrNames result.outputs);
        expected = 3;
      };
    };
}
