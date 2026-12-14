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
  traits =
    let
      traits = rec {
        host = {
          name = "host";
          class.nixos = _: _: null;
          needs = [ ];
          neededBy = [ ];
          synth = [ ];
        };
        server = {
          name = "server";
          needs = [
            nginx
            firewall
          ];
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
        firewall = {
          name = "firewall";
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
        web = {
          name = "web";
          needs = [ server ];
          neededBy = [ ];
          synth = [ ];
          class = { };
        };
        circA = {
          name = "circA";
          needs = [ circB ];
          neededBy = [ ];
          synth = [ ];
          class = { };
        };
        circB = {
          name = "circB";
          needs = [ circA ];
          neededBy = [ ];
          synth = [ ];
          class = { };
        };
      };

      inherit (nest) expandTraits expandNeededBy;
      traitNames = ts: map (t: t.name) ts;
    in
    {
      test-no-needs = {
        expr = traitNames (expandTraits [ traits.host ]);
        expected = [ "host" ];
      };
      test-direct-needs = {
        expr = builtins.sort builtins.lessThan (traitNames (expandTraits [ traits.server ]));
        expected = [
          "firewall"
          "nginx"
          "server"
        ];
      };
      test-transitive-needs = {
        expr = builtins.sort builtins.lessThan (traitNames (expandTraits [ traits.web ]));
        expected = [
          "firewall"
          "nginx"
          "server"
          "web"
        ];
      };
      test-diamond-dedup = {
        expr =
          let
            expanded = expandTraits [
              traits.web
              traits.server
            ];
            names = traitNames expanded;
          in
          builtins.length (builtins.filter (n: n == "server") names);
        expected = 1;
      };
      test-circular-needs-safe = {
        expr =
          let
            expanded = expandTraits [ traits.circA ];
          in
          builtins.sort builtins.lessThan (traitNames expanded);
        expected = [
          "circA"
          "circB"
        ];
      };
      test-neededby-injection = {
        expr =
          let
            expanded = expandNeededBy traits [
              traits.host
              traits.server
            ];
          in
          builtins.any (t: t.name == "monitoring") expanded;
        expected = true;
      };
      test-neededby-no-match = {
        expr =
          let
            expanded = expandNeededBy traits [ traits.host ];
          in
          builtins.any (t: t.name == "monitoring") expanded;
        expected = false;
      };
      test-needs-as-function = {
        expr =
          let
            dynT = {
              name = "dynamic";
              needs = [ traits.nginx ];
              neededBy = [ ];
              synth = [ ];
              class = { };
            };
            expanded = expandTraits [ dynT ];
          in
          builtins.sort builtins.lessThan (traitNames expanded);
        expected = [
          "dynamic"
          "nginx"
        ];
      };
    };
}
