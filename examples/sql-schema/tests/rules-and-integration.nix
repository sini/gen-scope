{
  lib,
  sql,
  genSchema,
  genGraph,
  schema ? sql.schema,
  fleet ? sql.fleet,
}:
{
  rules =
    let
      configs = sql.hostConfigs;
    in
    {
      # All servers get SSH (no WHERE = matches all)
      test-all-servers-have-ssh = {
        expr = builtins.all (name: configs.${name}.services.openssh.enable or false) (
          builtins.attrNames configs
        );
        expected = true;
      };

      # web-1 gets nginx (tagged "web")
      test-web1-has-nginx = {
        expr = configs.web-1.services.nginx.enable or false;
        expected = true;
      };

      # db-1 gets postgresql (tagged "database")
      test-db1-has-postgresql = {
        expr = configs.db-1.services.postgresql.enable or false;
        expected = true;
      };

      # db-1 does NOT get nginx (not tagged "web")
      test-db1-no-nginx = {
        expr = configs.db-1.services.nginx.enable or false;
        expected = false;
      };

      # web-1 gets ACME (has exposed port 443 via nginx)
      test-web1-has-acme = {
        expr = configs.web-1.security.acme.acceptTerms or false;
        expected = true;
      };

      # api-1 does NOT get ACME (port 50051 is not 443)
      test-api1-no-acme = {
        expr = configs.api-1.security.acme.acceptTerms or false;
        expected = false;
      };

      # web-1 gets sudo (alice has admin role, assigned to web-1)
      test-web1-has-sudo = {
        expr = configs.web-1.security.sudo.enable or false;
        expected = true;
      };

      # api-1 does NOT get sudo (bob is developer, no sudo)
      test-api1-no-sudo = {
        expr = configs.api-1.security.sudo.enable or false;
        expected = false;
      };

      # All prod servers get monitoring
      test-prod-servers-have-monitoring = {
        expr = builtins.all (name: configs.${name}.services.prometheus.exporters.node.enable or false) (
          builtins.attrNames configs
        );
        expected = true;
      };

      # Base module still present (hostname from nixos.nix)
      test-base-module-preserved = {
        expr = configs.web-1.networking.hostName;
        expected = "web-1";
      };

      # Base firewall ports still present after rule merge
      test-base-firewall-preserved = {
        expr = builtins.sort builtins.lessThan (configs.web-1.networking.firewall.allowedTCPPorts);
        expected = [
          80
          443
        ];
      };
    };

  # Convergence oracle: the loop⊥step split converges to a fixpoint via Kleene ascent —
  # gen-scope.circular drives repeated gen-dispatch.dispatch passes (web servers enriched
  # with has-nginx, then the nginx-monitoring rule fires on the enriched context).
  convergence =
    let
      configs = sql.hostConfigs;
    in
    {
      test-web-has-nginx-monitoring = {
        expr = configs.web-1.services.prometheus.exporters.nginx.enable or false;
        expected = true;
      };

      test-db-no-nginx-monitoring = {
        expr = configs.db-1.services.prometheus.exporters.nginx.enable or false;
        expected = false;
      };

      test-api-no-nginx-monitoring = {
        expr = configs.api-1.services.prometheus.exporters.nginx.enable or false;
        expected = false;
      };

      # web-2 also tagged "web" so should also get nginx monitoring
      test-web2-has-nginx-monitoring = {
        expr = configs.web-2.services.prometheus.exporters.nginx.enable or false;
        expected = true;
      };
    };

  integration = {
    test-full-pipeline = {
      # Schema → Fleet → Graph → DDL → ACL → Reachability all evaluate
      expr =
        sql.schema != null
        && sql.fleet != null
        && sql.kindNodes != null
        && sql.ddl != null
        && sql.effectiveAccess != null
        && sql.networkReachability != null;
      expected = true;
    };

    test-sql-query-against-fleet = {
      expr =
        let
          rows = sql.query "SELECT hostname FROM servers WHERE datacenter = 'us-east-1' ORDER BY hostname";
        in
        map (r: r.hostname) rows;
      expected = [
        "db-1"
        "web-1"
        "web-2"
      ];
    };

    test-ddl-count-matches-kinds = {
      # At least one table per kind, plus junction tables
      expr = builtins.length sql.ddl.tables >= 21;
      expected = true;
    };

    test-migration-order-valid = {
      # Migration order includes all 21 kinds
      expr = builtins.length sql.migrationOrder == 21;
      expected = true;
    };

    test-cross-model-acl-query = {
      # Combine SQL query with ACL synthesis: servers alice has sudo on
      expr =
        let
          sudoEntries = lib.filterAttrs (
            _: ea: builtins.elem "sudo" ea.actions && lib.hasPrefix "server:" ea.resource
          ) sql.effectiveAccess;
          serverNames = map (ea: lib.removePrefix "server:" ea.resource) (builtins.attrValues sudoEntries);
        in
        builtins.sort builtins.lessThan serverNames;
      expected = [
        "db-1"
        "web-1"
      ];
    };
  };

  # ─── Cross-library bridge demos ─────────────────────────────────
  # Showcases all 8 gen-* libraries in cross-library pipeline queries:
  #   gen-algebra, gen-schema, gen-scope, gen-graph,
  #   gen-select, gen-dispatch, gen-bind, nixpkgs lib

  bridge =
    let
      sel = sql.genSelect;
    in
    {
      # Pipeline 1: gen-select selector → filter instance graph nodes
      # "Which server-type nodes are in the instance graph?"
      test-select-to-graph = {
        expr =
          let
            prodSelector = sel.when (_id: ctx: (ctx.data _id).type == "server");
            ctx = {
              data = id: sql.instanceNodes.nodeData id;
              parent = _: null;
              children = _: [ ];
              ancestors = _: [ ];
              siblings = _: [ ];
            };
            serverNodes = builtins.filter (id: lib.hasPrefix "server:" id) sql.instanceNodes.nodes;
            matching = builtins.filter (id: sel.matches prodSelector id ctx) serverNodes;
          in
          builtins.sort builtins.lessThan matching;
        expected = [
          "server:api-1"
          "server:db-1"
          "server:web-1"
          "server:web-2"
        ];
      };

      # Pipeline 2: gen-select selector → gen-dispatch dispatch → action
      test-selector-derive-dispatch = {
        expr =
          let
            inherit (sql.genDispatch) mkProduction dispatch;
            match = sql.genDispatch.adapters.select.mkMatch sel;
            testRule =
              mkProduction
                {
                  identity = "bridge-test";
                }
                (sel.when (_id: ctx: builtins.elem "web" ((ctx.data _id).tags or [ ])))
                (
                  _id: _ctx: [
                    {
                      __action = "tagged";
                      value = true;
                    }
                  ]
                );
            serverCtx = sql.mkServerContext {
              tags = [
                "web"
                "proxy"
              ];
              environment = "prod";
            };
            result = dispatch { } {
              rules = [ testRule ];
              id = "test-server";
              context = serverCtx;
              inherit match;
              classify = _: "default";
              groupOrder = [ "default" ];
            };
          in
          builtins.length (result.actions.default or [ ]) > 0;
        expected = true;
      };

      # Pipeline 3: gen-schema introspection → gen-graph reachability
      # "Which schema kinds are reachable from 'server' via ref/parent edges?"
      test-schema-graph-reachability = {
        expr =
          let
            reachable = genGraph.reachableFrom sql.kindNodes "server";
          in
          builtins.sort builtins.lessThan reachable;
        expected = [
          "datacenter"
          "environment"
          "network"
          "subnet"
        ];
      };
    };
}
