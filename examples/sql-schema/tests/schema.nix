{
  lib,
  sql,
  genSchema,
  genGraph,
  schema ? sql.schema,
  fleet ? sql.fleet,
}:
{
  smoke = {
    test-fleet-loads = {
      expr = sql.rawFleet != null;
      expected = true;
    };
    test-fleet-has-servers = {
      expr = builtins.sort builtins.lessThan (builtins.attrNames sql.rawFleet.server);
      expected = [
        "api-1"
        "db-1"
        "web-1"
        "web-2"
      ];
    };
  };

  schema = {
    test-kind-count = {
      # 21 schema kinds (effective-access and network-reachability are synthesized, not schema kinds)
      expr = builtins.length schema._kindNames;
      expected = 21;
    };

    test-kind-names = {
      expr = schema._kindNames;
      expected = [
        "access-policy"
        "backend"
        "certificate"
        "datacenter"
        "dns-record"
        "domain"
        "environment"
        "firewall-rule"
        "interface"
        "ldap-group"
        "ldap-role"
        "loadbalancer"
        "network"
        "port"
        "schedule"
        "server"
        "service"
        "service-dependency"
        "subnet"
        "user"
        "vlan"
      ];
    };

    test-network-parent-is-datacenter = {
      expr = schema._topology.network.parent;
      expected = "datacenter";
    };

    test-subnet-parent-is-network = {
      expr = schema._topology.subnet.parent;
      expected = "network";
    };

    test-vlan-parent-is-subnet = {
      expr = schema._topology.vlan.parent;
      expected = "subnet";
    };

    test-interface-parent-is-server = {
      expr = schema._topology.interface.parent;
      expected = "server";
    };

    test-port-parent-is-service = {
      expr = schema._topology.port.parent;
      expected = "service";
    };

    test-backend-parent-is-loadbalancer = {
      expr = schema._topology.backend.parent;
      expected = "loadbalancer";
    };

    test-dns-record-parent-is-domain = {
      expr = schema._topology.dns-record.parent;
      expected = "domain";
    };

    test-roots = {
      # Roots = kinds with no parent in topology (may still have ref edges)
      expr = schema._roots;
      expected = [
        "access-policy"
        "certificate"
        "datacenter"
        "domain"
        "environment"
        "firewall-rule"
        "ldap-group"
        "ldap-role"
        "loadbalancer"
        "schedule"
        "server"
        "service"
        "service-dependency"
        "user"
      ];
    };

    test-server-ref-fields = {
      expr = builtins.sort builtins.lessThan (builtins.attrNames schema.server.refs);
      expected = [
        "datacenter"
        "environment"
        "replaces"
        "subnet"
      ];
    };

    test-user-ref-fields = {
      expr = builtins.sort builtins.lessThan (builtins.attrNames schema.user.refs);
      expected = [
        "ldap-role"
        "manager"
        "servers"
      ];
    };
  };

  refinement = {
    test-valid-cidr-passes = {
      expr = fleet.network."us-east-1.primary".cidr;
      expected = "10.0.0.0/16";
    };

    test-invalid-cidr-fails = {
      expr =
        let
          badFleet = sql.rawFleet // {
            network = {
              bad = {
                cidr = "not-cidr";
                datacenter = "us-east-1";
              };
            };
          };
          result = builtins.tryEval (builtins.deepSeq (sql.evalSchema badFleet).fleet.network { });
        in
        result.success;
      expected = false;
    };

    test-valid-env-tier = {
      expr = fleet.environment.prod.tier;
      expected = "prod";
    };

    test-invalid-env-tier-fails = {
      expr =
        let
          badFleet = sql.rawFleet // {
            environment = {
              bad = {
                tier = "invalid";
              };
            };
          };
          result = builtins.tryEval (builtins.deepSeq (sql.evalSchema badFleet).fleet.environment { });
        in
        result.success;
      expected = false;
    };

    test-valid-vlan-id = {
      expr = fleet.vlan."us-east-1.primary.web.100".id;
      expected = 100;
    };

    test-valid-mac-address = {
      expr = fleet.interface."web-1.eth0".mac;
      expected = "00:11:22:33:44:01";
    };

    test-valid-tcp-port = {
      expr = fleet.port."nginx.http".number;
      expected = 80;
    };
  };
}
