{
  lib,
  sql,
  genSchema,
  genGraph,
  schema ? sql.schema,
  fleet ? sql.fleet,
}:
{
  fleet-eval = {
    test-server-count = {
      expr = builtins.length (builtins.attrNames fleet.server);
      expected = 4;
    };

    test-server-hostname = {
      expr = fleet.server.web-1.hostname;
      expected = "web-1";
    };

    test-server-has-name = {
      expr = fleet.server.web-1.name;
      expected = "web-1";
    };

    test-server-datacenter-ref-resolves = {
      expr = fleet.server.web-1.datacenter.region;
      expected = "us-east";
    };

    test-server-environment-ref-resolves = {
      expr = fleet.server.web-1.environment.tier;
      expected = "prod";
    };

    test-server-subnet-ref-resolves = {
      expr = fleet.server.web-1.subnet.cidr;
      expected = "10.0.1.0/24";
    };

    test-server-self-ref-resolves = {
      expr = fleet.server.web-2.replaces.hostname;
      expected = "web-1";
    };

    test-server-self-ref-null = {
      expr = fleet.server.web-1.replaces;
      expected = null;
    };

    test-interface-server-ref = {
      expr = fleet.interface."web-1.eth0".server.hostname;
      expected = "web-1";
    };

    test-interface-vlan-ref = {
      expr = fleet.interface."web-1.eth0".vlan.vlan-name;
      expected = "web-vlan";
    };

    test-service-server-ref = {
      expr = fleet.service.nginx.server.hostname;
      expected = "web-1";
    };

    test-dns-record-nullable-server = {
      expr = fleet.dns-record."example.com.web".server.hostname;
      expected = "web-1";
    };

    test-dns-record-nullable-lb = {
      expr = fleet.dns-record."api.example.com.api".loadbalancer.algorithm;
      expected = "roundrobin";
    };

    test-user-servers-setof = {
      expr = builtins.length fleet.user.alice.servers;
      expected = 2;
    };

    test-user-servers-resolved = {
      expr = map (s: s.hostname) fleet.user.alice.servers;
      expected = [
        "web-1"
        "db-1"
      ];
    };

    test-user-manager-self-ref = {
      expr = fleet.user.bob.manager.uid;
      expected = 1000;
    };

    test-user-manager-null = {
      expr = fleet.user.alice.manager;
      expected = null;
    };

    test-lb-failover-self-ref = {
      expr = fleet.loadbalancer.lb-prod-east-standby.failover.name;
      expected = "lb-prod-east";
    };

    test-service-dependency-refs = {
      expr = fleet.service-dependency.api-needs-postgres.upstream.name;
      expected = "postgres";
    };

    test-backend-service-ref = {
      expr = fleet.backend."lb-prod-east.nginx-1".service.name;
      expected = "nginx";
    };

    test-access-policy-role-ref = {
      expr = fleet.access-policy.ops-server-sudo.ldap-role.name;
      expected = "admin";
    };

    test-certificate-lb-ref = {
      expr = fleet.certificate.wildcard-example.loadbalancer.name;
      expected = "lb-prod-east";
    };

    test-schedule-server-ref = {
      expr = fleet.schedule.db-backup.server.hostname;
      expected = "db-1";
    };
  };
}
