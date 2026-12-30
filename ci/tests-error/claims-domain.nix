{
  genScope,
  genGraph,
  genPreludeLib,
  ...
}:
let
  H = import ./_helpers.nix { inherit genScope genPreludeLib; };
  F = import ../tests/_fixtures/claims-domain.nix { inherit genScope genGraph; };
  inherit (F) get pair;
  groups =
    sets: f: builtins.foldl' (a: b: a // b) { } (builtins.attrValues (builtins.mapAttrs f sets));
  refuses = message: expr: {
    inherit expr;
    expectedError = {
      type = "ThrownError";
      msg = H.exactly message;
    };
  };
  unknown =
    host: refuses "gen-scope: names of host '${host}' spawn 'job' cannot be known. Supply parseParent.";
  absent = id: refuses "gen-scope: node '${id}' not reachable from roots";
  clash =
    a: b: id:
    refuses "gen-scope: hosts '${a}' and '${b}' each spawn a child '${id}'. A spawned key is the child's id in the whole scope, so this is one id naming two nodes, and a read by id could answer only one of them. Write the key as `\"${id}@\${id}\"` in the builder and pass the exported `parseParent` to the evaluation. If one shared node was meant, register it in the scope and select it through `children`.";
  blocked = name: refusal: ev: key: {
    "test-${name}-lookup" = refusal (get ev key);
    "test-${name}-prefix" = refusal (builtins.head ev.allNodeIds);
  };
  bad = F.language "bad" { };
  mask = F.language "mask" { };
in
{
  config.flake.testsError.claims-domain-refusals = {
    test-nested-duplicate = clash "mid-a" "mid-b" "one" (get (F.nested (_: "one") { } { }) "one");
    test-unplaced-source = unknown "zeta" (get (F.dependent false null) "copy-D");
    test-unplaced-duplicate-source = clash "db" "web" "src" (
      get (F.dependent true null) "copy-fallback"
    );
    test-placed-source-excludes-fallback = absent "copy-fallback" (
      get (F.dependent true "db") "copy-fallback"
    );
    test-invalid-source-blocks-unplaced-fallback = refuses "gen-scope: 'src' is placed at 'none', which does not spawn it. Correct parseParent to name the actual parent." (
      get (F.dependent false "none") "copy-fallback"
    );
    test-place-the-deferred-read =
      let
        ev = (import ../tests/_fixtures/one-id-two-hosts.nix { inherit genScope genGraph; }).run {
          hosts = [
            "a"
            "b"
            "z"
          ];
          opts.parseParent = id: if id == "mid" then "b" else null;
          builder =
            s: id:
            if id == "a" then
              { seed.decls.at = "red"; }
            else if id == "b" then
              { mid.decls.at = (s.node "seed").decls.at; }
            else
              let
                t = builtins.tryEval (s.node "mid").decls.at;
              in
              {
                "leaf-${if t.success then t.value else "none"}" = { };
              };
        };
      in
      refuses "gen-scope: names of host 'z' spawn 'job' cannot be known. Supply parseParent. Check reads inside placed records (mid under b). Unplaced candidates: seed under a." (
        get ev "leaf-red"
      );
    test-uncertain-grown-dependency = unknown "z" (get (F.viaSeed false true).ev "other");
    test-uncertain-grown-list = unknown "z" (builtins.head (F.viaSeed false true).ev.allNodeIds);
    test-uncertain-read-through-a-minted-record = unknown "z" (F.viaSeed false true).value;
    test-caught = clash "db" "zeta" "backup@db" (get F.caught "found");
    test-invalid-record-fallback = unknown "z" (get bad "ghost");
    test-duplicate-seed = clash "a" "z" "seed" (get mask "seed");
  }
  //
    groups
      {
        missing = "missing";
        empty = "idle";
      }
      (
        name: target:
        let
          fail = refuses "gen-scope: 'P' is placed at '${target}', which does not spawn it. Correct parseParent to name the actual parent.";
        in
        blocked "path-${name}" fail (F.paths "a" target) "x"
        // blocked "reordered-path-${name}" fail (F.paths "y" target) "x"
      )
  // blocked "masked" (clash "a" "z" "seed") mask "result"
  // blocked "invalid-record" (unknown "z") bad "real"
  // groups F.programs (
    name: p:
    let
      ev = p.build { };
    in
    {
      "test-unplaced-${name}" = unknown p.host (builtins.deepSeq (p.query ev) true);
      "test-unplaced-${name}-prefix" = unknown p.host (builtins.head ev.allNodeIds);
    }
  )
  // groups F.orders (
    name: hosts:
    let
      good = builtins.head hosts;
      badHost = builtins.elemAt hosts 1;
      key = "backup@${good}";
      read = opts: f: get (pair hosts opts f) key;
    in
    {
      "test-dead-${name}" = unknown badHost (read { } F.dead);
      "test-unplaced-by-parser-${name}" = unknown badHost (read { parseParent = _: null; } F.dead);
      "test-absent-dependency-${name}" = unknown badHost (
        read { } (s: _: { "c-${F.read s "nobody"}" = { }; })
      );
      "test-direct-dependent-${name}" = unknown badHost (
        get (pair hosts { } (F.copy good)) "copy-${good} nightly"
      );
      "test-clash-${name}" = clash "a" "z" key (read { } (_: _: { ${key}.decls.at = "also"; }));
    }
  )
  // groups F.trios (
    d: t:
    let
      inherit (t) b c;
    in
    blocked "chain-${d}" (unknown b) (t.chain false { }) "final-blue"
    // blocked "chain-duplicate-${d}" (unknown b) (t.chain true { }) "final-blue"
    // blocked "placed-duplicate-${d}" (clash "a" "c" "final-blue") (t.chain true t.placed) "final-blue"
    // blocked "hidden-${d}" (unknown b) (t.hidden true) "prize"
    // blocked "empty-${d}" (unknown b) (t.hidden false) "prize"
    // blocked "third-${d}" (unknown c) t.third "seed"
    // blocked "broken-${d}" (unknown c) t.broken "seed"
    // {
      "test-chain-fallback-${d}" = unknown b (get (t.chain false { }) "final-pending");
      "test-third-result-${d}" = unknown c (get t.third "final-red");
      "test-absent-mixed-${d}" = absent "q" (get t.mixed "q");
      "test-absent-constant-${d}" = absent "q" (get t.constant "q");
      "test-absent-positive-p-${d}" = absent "p" (get t.positive "p");
      "test-absent-positive-q-${d}" = absent "q" (get t.positive "q");
    }
    //
      groups
        {
          one = 1;
          eight = 8;
          sixty-four = 64;
        }
        (
          name: depth:
          let
            deep = F.deep (d == "descending") depth;
          in
          blocked "payload-${name}-${d}" (unknown deep.reader) deep.ev "answer-red"
        )
  );
}
