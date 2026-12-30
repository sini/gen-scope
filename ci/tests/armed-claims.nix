# A builder that catches a refused read still declares the names it returned.
{ genScope, genGraph, ... }:
let
  F = import ./_fixtures/one-id-two-hosts.nix { inherit genScope genGraph; };
  hosts = [
    "a"
    "h"
    "z"
  ];
  each = value: builtins.listToAttrs (map (name: { inherit name value; }) hosts);
  at = s: id: (s.node id).decls.at;
  program =
    {
      access,
      placed,
      caught,
      clash ? false,
      order ? hosts,
    }:
    let
      relation = F.declares {
        a = [ ];
        h = [ ];
        z = if access == "declared" then [ "a" ] else [ ];
      };
      opts =
        (if access == "unarmed" then { } else { declaredDependencies = relation; })
        // (
          if placed then
            { parseParent = id: if builtins.substring 0 5 id == "leaf-" then "z" else null; }
          else
            { }
        );
      builder =
        s: id:
        if id == "a" then
          { seed.decls.at = "s"; }
        else if id == "h" then
          (if clash then { leaf-pending.decls.at = "from-h"; } else { })
        else
          let
            red = at s "a";
            trial = builtins.tryEval red;
            suffix = if caught && !trial.success then "pending" else red;
          in
          {
            "leaf-${suffix}".decls.at = if clash then "from-z" else "done";
          };
      kinds = genScope.mkKinds [
        (genScope.mkKind { } "job")
        (genScope.mkKind {
          below = [ "job" ];
          spawns.job = {
            produced = "job";
            inherit builder;
          };
        } "host")
      ];
    in
    genScope.eval opts
      {
        inherit at;
        imports = _: _: [ ];
        marks = _: _: [ ];
        children = _: _: { };
      }
      (
        genScope.mkRoots {
          inherit kinds;
          parentGraph = genScope.graph.nodes order;
          kindById = each "host";
          decls = each { } // {
            a.at = "red";
          };
        }
      );

  attempt = v: (builtins.tryEval (builtins.deepSeq v v)).value;
  reads = ev: key: {
    record = attempt (ev.node key).decls.at;
    value = attempt (ev.get key "at");
    names = attempt (genScope.childrenIds ev "z");
    subtree = attempt (builtins.attrNames (ev.subtreeOf "z"));
    ids = attempt ev.allNodeIds;
    seed = attempt (ev.get "seed" "at");
  };
  route =
    placed: access: caught:
    let
      ev = program { inherit placed access caught; };
      denied = access == "undeclared";
      key = if denied && caught then "leaf-pending" else "leaf-red";
      other = if key == "leaf-red" then "leaf-pending" else "leaf-red";
      served = caught || !denied;
    in
    {
      expr = (reads ev key) // {
        absent = attempt (ev.node other).decls.at;
      };
      expected = {
        record = if served then "done" else false;
        value = if served then "done" else false;
        names = if served then [ key ] else false;
        subtree =
          if served then
            [
              key
              "z"
            ]
          else
            false;
        ids =
          if served then
            [
              "a"
              "seed"
              "h"
              "z"
              key
            ]
          else
            false;
        seed = if served then "s" else false;
        absent = false;
      };
    };
  competing =
    order: access:
    let
      ev = program {
        inherit order access;
        placed = false;
        caught = true;
        clash = true;
      };
      denied = access == "undeclared";
      leaf = if denied then "leaf-pending" else "leaf-red";
      children = {
        a = "seed";
        h = "leaf-pending";
        z = leaf;
      };
    in
    {
      expr = (reads ev "leaf-pending") // {
        h = genScope.childrenIds ev "h";
        red = attempt (ev.node "leaf-red").decls.at;
      };
      expected = {
        record = if denied then false else "from-h";
        value = if denied then false else "from-h";
        h = [ "leaf-pending" ];
        names = [ leaf ];
        subtree = [
          leaf
          "z"
        ];
        ids =
          if denied then
            false
          else
            builtins.concatMap (id: [
              id
              children.${id}
            ]) order;
        seed = if denied then false else "s";
        red = if denied then false else "from-z";
      };
    };
in
{
  flake.tests.armed-claims =
    builtins.foldl'
      (
        tests: access:
        tests
        // {
          "test-${access}-caught" = route false access true;
          "test-${access}-uncaught" = route false access false;
          "test-${access}-placed-caught" = route true access true;
          "test-${access}-placed-uncaught" = route true access false;
          "test-${access}-two-builders" = competing hosts access;
          "test-${access}-two-builders-reversed" = competing [ "z" "h" "a" ] access;
        }
      )
      { }
      [
        "undeclared"
        "declared"
        "unarmed"
      ];
}
