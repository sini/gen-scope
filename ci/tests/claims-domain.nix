{ genScope, genGraph, ... }:
let
  F = import ./_fixtures/claims-domain.nix { inherit genScope genGraph; };
  inherit (F) get pair exported;
  check = expected: expr: { inherit expected expr; };
  order = F.language "order" { };
  groups =
    sets: f: builtins.foldl' (a: b: a // b) { } (builtins.attrValues (builtins.mapAttrs f sets));
in
{
  flake.tests.claims-domain = {
    test-placed-payload-reads-its-own-child =
      let
        ev = pair [ "a" "b" ] { parseParent = k: if k == "seed" then "b" else null; } (
          s: _: {
            seed.decls.at = "red";
            copy.decls.at = (s.node "seed").decls.at;
          }
        );
      in
      check "red" (get ev "copy");
    test-placed-payload-reads-the-other-root =
      let
        ev = pair [ "a" "b" ] { parseParent = k: if k == "mid" then "b" else null; } (
          s: _: { mid.decls.at = (s.node "a").id; }
        );
      in
      check "a" (get ev "mid");
    test-placed-paths =
      let
        one =
          first:
          map
            (
              parent:
              let
                ev = F.paths first parent;
              in
              [
                (get ev "P")
                (get ev "x")
                (ev.node "x").decls.at
                (genScope.childrenIds ev "P")
              ]
            )
            [
              first
              "Q"
              "S"
            ];
        row = v: [
          v
          v
          v
          [ "x" ]
        ];
      in
      check
        [
          [
            (row "a")
            (row "b")
            (row "c")
          ]
          [
            (row "y")
            (row "b")
            (row "c")
          ]
        ]
        (
          map one [
            "a"
            "y"
          ]
        );
    test-a-held-parent-keeps-its-children =
      check
        [
          [ "P" ]
          [ "P" ]
          [ "P" ]
          [ "P" ]
        ]
        (
          map (target: genScope.childrenIds (F.paths "a" target) "a") [
            "idle"
            "missing"
            "a"
            null
          ]
        );
    test-placed-seed-through-a-grown-record =
      let
        inherit (F.viaSeed true true) ev kid value;
      in
      check
        [
          "red"
          [ "leaf-red" ]
          "done"
          "red"
          "plain"
          [
            "a"
            "other"
            "seed"
            "h"
            kid
            "z"
            "leaf-red"
          ]
        ]
        [
          value
          (genScope.childrenIds ev "z")
          (get ev "leaf-red")
          (get ev "seed")
          (get ev "other")
          ev.allNodeIds
        ];
    test-minted-value-beside-independent-names = check "red" (F.viaSeed false false).value;
    test-local-fallback-through-a-grown-record = check [ "leaf-pending" ] (
      genScope.childrenIds (F.viaSeed false true).ev "z"
    );
    test-placed-source =
      check
        [
          [
            "copy-D"
            "ok"
          ]
          [
            "copy-D"
            "ok"
          ]
          [
            "copy-fallback"
            "ok"
          ]
        ]
        (
          map
            (
              ev:
              let
                key = builtins.head (genScope.childrenIds ev "zeta");
              in
              [
                key
                (genScope.children ev "zeta").${key}._eval.at
              ]
            )
            [
              (F.dependent false "db")
              (F.dependent true "db")
              (F.dependent false "none")
            ]
        );
    test-nested-source = check "mid-b" (get (F.nested (id: "leaf-${id}") { } { }) "leaf-mid-b");
    test-producer-order =
      check
        {
          local = [
            "bKey"
            "aKey"
          ];
          global = [
            "a"
            "seed"
            "z"
            "bKey"
            "aKey"
          ];
        }
        {
          local = genScope.childrenIds order "z";
          global = order.allNodeIds;
        };
    test-placed-seed = check "good" (
      get (F.language "mask" { parseParent = k: if k == "seed" then "a" else null; }) "result"
    );
  }
  // groups F.programs (
    name: p: {
      "test-placed-${name}" = check p.expected (p.query (p.build (p.opts or exported)));
    }
  )
  // groups F.orders (
    name: hosts:
    let
      good = builtins.head hosts;
      bad = builtins.elemAt hosts 1;
      key = "backup@${good}";
      held = pair hosts { } F.dead;
    in
    {
      "test-local-${name}" =
        check
          [ "${good} nightly" true ]
          [
            (genScope.children held good).${key}._eval.at
            (held.subtreeOf good != { })
          ];
      "test-known-names-${name}" = check "${good} nightly" (
        get (pair hosts { } (_: _: { sick = throw "bad child"; })) key
      );
      "test-placed-beside-failure-${name}" = check "${good} nightly" (
        get (pair hosts exported F.dead) key
      );
      "test-placed-dependent-${name}" = check bad (
        get (pair hosts exported (F.copy good)) "copy-${good} nightly"
      );
    }
  )
  // groups F.trios (
    d: t:
    let
      inherit (t) a b c;
      qualified = t.chain false t.placed;
    in
    {
      "test-placed-chain-${d}" =
        check
          {
            value = "last";
            ids = [
              a
              "seed"
              b
              "mid-red"
              c
              "final-blue"
            ];
          }
          {
            value = get qualified "final-blue";
            ids = qualified.allNodeIds;
          };
      "test-payload-${d}" = check [ "payload" "payload" ] (
        map (opts: get (t.payload opts) "fixed") [
          { }
          t.placed
        ]
      );
      "test-discarded-read-${d}" = check "red" (get t.discarded "seed");
      "test-independent-names-${d}" = check [ a "seed" b c ] t.discarded.allNodeIds;
      "test-mutual-absence-${d}" = check [ a "seed" b c ] t.mutual.allNodeIds;
      "test-conditional-names-${d}" = check [ a "x" b c ] t.positive.allNodeIds;
    }
    // groups { inherit (t) mixed constant; } (
      variant: ev: {
        "test-${variant}-${d}" =
          check
            {
              x = "base";
              p = "chosen";
              ids = [
                a
                "x"
                b
                "p"
                c
              ];
            }
            {
              x = get ev "x";
              p = get ev "p";
              ids = ev.allNodeIds;
            };
      }
    )
  );
}
