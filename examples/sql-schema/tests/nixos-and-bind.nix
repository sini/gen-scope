{
  lib,
  sql,
  genSchema,
  genGraph,
  schema ? sql.schema,
  fleet ? sql.fleet,
}:
{
  bind = {
    test-wrapped-is-true = {
      expr = (sql.buildServerModule sql.rawFleet "web-1").wrapped;
      expected = true;
    };

    test-signature-bound-keys = {
      expr = builtins.sort builtins.lessThan (
        builtins.attrNames (sql.buildServerModule sql.rawFleet "web-1").signature.bound
      );
      expected = [
        "fleet"
        "server"
        "serverName"
      ];
    };

    test-advertised-args-empty = {
      # All args are bound, so no remaining advertised args
      expr = (sql.buildServerModule sql.rawFleet "web-1").advertisedArgs;
      expected = { };
    };

    test-eval-server-config-host-name = {
      expr = (sql.evalServerConfig sql.rawFleet "web-1").networking.hostName;
      expected = "web-1";
    };

    # One name per evaluation: `evalServerConfig`, with no second spelling beside it.
    test-eval-server-module-not-exported = {
      expr = sql ? evalServerModule;
      expected = false;
    };

    test-contract-violation = {
      expr =
        let
          badFleet = sql.rawFleet // {
            server = {
              bad = {
                os = "nixos";
              };
            };
          };
          result = builtins.tryEval (
            builtins.deepSeq (sql.evalServerConfig (sql.evalSchema badFleet).fleet "bad") { }
          );
        in
        result.success;
      expected = false;
    };
  };

  nixos =
    let
      configs = sql.nixosConfigs;
    in
    {
      # Basic config generation
      test-web1-hostname = {
        expr = configs.web-1.networking.hostName;
        expected = "web-1";
      };

      test-web1-open-ports = {
        expr = builtins.sort builtins.lessThan configs.web-1.networking.firewall.allowedTCPPorts;
        expected = [
          80
          443
        ];
      };

      test-db1-no-exposed-ports = {
        # postgres port has expose = false
        expr = configs.db-1.networking.firewall.allowedTCPPorts;
        expected = [ ];
      };

      test-web2-no-services = {
        # web-2 has no services assigned
        expr = configs.web-2.networking.firewall.allowedTCPPorts;
        expected = [ ];
      };

      test-api1-grpc-port = {
        expr = configs.api-1.networking.firewall.allowedTCPPorts;
        expected = [ 50051 ];
      };

      # User provisioning from LDAP
      test-web1-has-alice = {
        expr = configs.web-1.users.users ? alice;
        expected = true;
      };

      test-web1-alice-has-wheel = {
        # alice has admin role with sudo permission
        expr = builtins.elem "wheel" configs.web-1.users.users.alice.extraGroups;
        expected = true;
      };

      test-api1-has-bob = {
        expr = configs.api-1.users.users ? bob;
        expected = true;
      };

      test-api1-bob-no-wheel = {
        # bob is developer, no sudo
        expr = builtins.elem "wheel" (configs.api-1.users.users.bob.extraGroups or [ ]);
        expected = false;
      };

      # Post-eval queries
      test-servers-with-port-443 = {
        # only web-1 has nginx with exposed 443
        expr = builtins.attrNames (sql.nixosQueries.serversWithPort configs 443);
        expected = [ "web-1" ];
      };

      test-servers-with-sudo = {
        # alice is on web-1 and db-1 with sudo
        expr = builtins.sort builtins.lessThan (
          builtins.attrNames (sql.nixosQueries.serversWithSudo configs)
        );
        expected = [
          "db-1"
          "web-1"
        ];
      };

      test-all-open-ports = {
        expr = sql.nixosQueries.allOpenPorts configs;
        expected = {
          web-1 = [
            80
            443
          ];
          web-2 = [ ];
          db-1 = [ ];
          api-1 = [ 50051 ];
        };
      };

      test-servers-in-prod = {
        expr = builtins.sort builtins.lessThan (
          builtins.attrNames (sql.nixosQueries.serversInEnv configs "prod")
        );
        expected = [
          "api-1"
          "db-1"
          "web-1"
          "web-2"
        ];
      };

      # Cron jobs from schedules
      test-db1-has-backup-cron = {
        expr = builtins.length configs.db-1.services.cron.systemCronJobs;
        expected = 1;
      };

      test-web1-has-logrotate-cron = {
        expr = builtins.length configs.web-1.services.cron.systemCronJobs;
        expected = 1;
      };

      # ─── Config-path queries: SELECT WHERE on NixOS config properties ───

      # "Show me all servers where the firewall has port 443 open"
      test-where-firewall-has-443 = {
        expr = builtins.attrNames (
          sql.nixosQueries.serversWhere configs [ "networking" "firewall" "allowedTCPPorts" ] (
            ports: builtins.elem 443 ports
          )
        );
        expected = [ "web-1" ];
      };

      # "Show me all servers where openssh is enabled"
      test-where-ssh-enabled = {
        expr = builtins.sort builtins.lessThan (
          builtins.attrNames (
            sql.nixosQueries.serversWhere configs [ "services" "openssh" "enable" ] (v: v == true)
          )
        );
        expected = [
          "api-1"
          "db-1"
          "web-1"
          "web-2"
        ];
      };

      # "Show me servers that have cron jobs configured"
      test-where-has-cron-jobs = {
        expr = builtins.sort builtins.lessThan (
          builtins.attrNames (
            sql.nixosQueries.serversWhere configs [ "services" "cron" "systemCronJobs" ] (jobs: jobs != [ ])
          )
        );
        expected = [
          "db-1"
          "web-1"
        ];
      };

      # "Show me servers where a specific user exists"
      test-where-user-alice-exists = {
        expr = builtins.sort builtins.lessThan (
          builtins.attrNames (
            sql.nixosQueries.serversWhere configs [ "users" "users" ] (users: users ? alice)
          )
        );
        expected = [
          "db-1"
          "web-1"
        ];
      };

      # "Extract hostnames of servers that have any open ports"
      test-select-hostnames-with-open-ports = {
        expr = sql.nixosQueries.selectFromConfigs configs (cfg: cfg.networking.hostName) (
          hostname:
          let
            cfg = configs.${hostname};
          in
          cfg.networking.firewall.allowedTCPPorts != [ ]
        );
        expected = {
          web-1 = "web-1";
          api-1 = "api-1";
        };
      };

      # "Which servers have the 'database' tag?"
      test-where-tagged-database = {
        expr = builtins.attrNames (
          sql.nixosQueries.serversWhere configs [ "environment" "etc" "server-tags" "text" ] (
            tags: lib.hasInfix "database" tags
          )
        );
        expected = [ "db-1" ];
      };
    };

  # ─── SQL queries against rendered NixOS configs ─────────────────
  # queryHostConfigs flattens host configs into a "hosts" table and
  # evaluates SQL strings against it — querying the BUILT config,
  # not the input fleet data.

  config-queries =
    let
      qhc = sql.queryHostConfigs;
    in
    {
      # "Which hosts have nginx enabled?"
      test-sql-nginx-hosts = {
        expr = builtins.sort builtins.lessThan (
          map (r: r.name) (qhc "SELECT name FROM hosts WHERE nginx_enabled = true")
        );
        expected = [
          "web-1"
          "web-2"
        ]; # both tagged "web"
      };

      # "Which hosts have postgresql enabled?"
      test-sql-postgresql-hosts = {
        expr = map (r: r.name) (qhc "SELECT name FROM hosts WHERE postgresql_enabled = true");
        expected = [ "db-1" ];
      };

      # "Which hosts have sudo enabled?"
      test-sql-sudo-hosts = {
        expr = builtins.sort builtins.lessThan (
          map (r: r.name) (qhc "SELECT name FROM hosts WHERE sudo_enabled = true")
        );
        expected = [
          "db-1"
          "web-1"
        ];
      };

      # "Which hosts have ACME certs?"
      test-sql-acme-hosts = {
        expr = map (r: r.name) (qhc "SELECT name FROM hosts WHERE acme_enabled = true");
        expected = [ "web-1" ];
      };

      # "Show me hostnames and their open TCP ports for hosts with ports open"
      # Use a Nix filter on the SQL result since list-emptiness isn't expressible in our SQL subset
      test-sql-hostname-ports = {
        expr = builtins.sort (a: b: a.hostname < b.hostname) (
          builtins.filter (r: r.open_tcp_ports != [ ]) (qhc "SELECT hostname, open_tcp_ports FROM hosts")
        );
        expected = [
          {
            hostname = "api-1";
            open_tcp_ports = [ 50051 ];
          }
          {
            hostname = "web-1";
            open_tcp_ports = [
              80
              443
            ];
          }
        ];
      };

      # "Which hosts have users but no sudo?"
      test-sql-users-no-sudo = {
        expr = map (r: r.name) (
          qhc "SELECT name FROM hosts WHERE user_count != 0 AND sudo_enabled = false"
        );
        expected = [ "api-1" ]; # bob is developer on api-1, no sudo
      };

      # "Hosts with monitoring enabled"
      test-sql-monitoring = {
        expr = builtins.length (qhc "SELECT name FROM hosts WHERE monitoring_enabled = true");
        expected = 4; # all servers are prod
      };

      # "Hosts with cron jobs"
      test-sql-cron-hosts = {
        expr = builtins.sort builtins.lessThan (
          map (r: r.name) (qhc "SELECT name FROM hosts WHERE cron_job_count != 0")
        );
        expected = [
          "db-1"
          "web-1"
        ];
      };

      # ─── Comparison operators (>, >=, <, <=) ───

      # "Servers with more than 4 cores"
      test-sql-gt-cores = {
        expr = map (r: r.hostname) (sql.query "SELECT hostname FROM servers WHERE cores > 4");
        expected = [ "db-1" ]; # db-1 has 8 cores
      };

      # "Servers with at least 16GB RAM"
      test-sql-gte-ram = {
        expr = builtins.sort builtins.lessThan (
          map (r: r.hostname) (sql.query "SELECT hostname FROM servers WHERE ram_gb >= 16")
        );
        expected = [
          "api-1"
          "db-1"
        ]; # api-1 has 16, db-1 has 32
      };

      # "Ports below 1024"
      test-sql-lt-ports = {
        expr = builtins.sort builtins.lessThan (
          map (r: r.number) (sql.query "SELECT number FROM ports WHERE number < 1024")
        );
        expected = [
          80
          443
        ];
      };

      # "Servers with 4 or fewer cores"
      test-sql-lte-cores = {
        expr = builtins.sort builtins.lessThan (
          map (r: r.hostname) (sql.query "SELECT hostname FROM servers WHERE cores <= 4")
        );
        expected = [
          "api-1"
          "web-1"
          "web-2"
        ];
      };

      # Combined: "High-spec servers in us-east-1"
      test-sql-gt-and = {
        expr = map (r: r.hostname) (
          sql.query "SELECT hostname FROM servers WHERE cores > 4 AND datacenter = 'us-east-1'"
        );
        expected = [ "db-1" ];
      };

      # ─── LIKE operator ───

      # "Servers with hostnames starting with 'web'"
      test-sql-like-prefix = {
        expr = builtins.sort builtins.lessThan (
          map (r: r.hostname) (sql.query "SELECT hostname FROM servers WHERE hostname LIKE 'web%'")
        );
        expected = [
          "web-1"
          "web-2"
        ];
      };

      # "Servers with hostnames ending with '-1'"
      test-sql-like-suffix = {
        expr = builtins.sort builtins.lessThan (
          map (r: r.hostname) (sql.query "SELECT hostname FROM servers WHERE hostname LIKE '%-1'")
        );
        expected = [
          "api-1"
          "db-1"
          "web-1"
        ];
      };

      # "Servers with hostnames containing 'b'"
      test-sql-like-contains = {
        expr = builtins.sort builtins.lessThan (
          map (r: r.hostname) (sql.query "SELECT hostname FROM servers WHERE hostname LIKE '%b%'")
        );
        expected = [
          "db-1"
          "web-1"
          "web-2"
        ];
      };

      # "Full config summary: hostname, services, users"
      test-sql-config-summary = {
        expr =
          let
            r = builtins.head (
              qhc "SELECT hostname, nginx_enabled, postgresql_enabled, sudo_enabled, user_count FROM hosts WHERE name = 'web-1'"
            );
          in
          {
            inherit (r)
              hostname
              nginx_enabled
              postgresql_enabled
              sudo_enabled
              user_count
              ;
          };
        expected = {
          hostname = "web-1";
          nginx_enabled = true;
          postgresql_enabled = false;
          sudo_enabled = true;
          user_count = 1;
        };
      };
    };
}
