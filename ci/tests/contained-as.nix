# EVERY CONTAINMENT EDGE GEN-SCOPE BUILDS HAS A LABEL, AND NO RECORD CARRIES IT (den-hoag-f77c8 U1a).
# The query `containedAs ev id` answers a spawned child's entry label, an `nta` child's NTA
# name and a root's `mkRoots` label; every record keeps the base's keys. The refusals are message
# cells in `ci/tests-error.nix`'s `contained-as-refusals`; these are the admitting half, with each
# refusal's boolean beside it.
{ genScope, ... }:
let
  S = genScope;
  inherit (S) mkKind mkKinds mkRoots;

  leafAt = label: key: _self: id: {
    "${id}/${label}/${key}" = {
      decls = { };
    };
  };
  entry = produced: label: key: {
    inherit produced;
    builder = leafAt label key;
  };

  # A host declaring the given entries over `below`; one root `h` of that kind.
  scopeWith =
    below: spawns:
    mkRoots {
      kinds = mkKinds [
        (mkKind { } "needle")
        (mkKind { } "thread")
        (mkKind { inherit below spawns; } "host")
      ];
      parentGraph = S.graph.node "h";
      kindById.h = "host";
    };
  evOver = S.eval { parseParent = id: if id == "h" then null else "h"; } { children = _: _: { }; };
  evWith = below: spawns: evOver (scopeWith below spawns);

  # A2: two labels producing one kind on one host.
  twoScope = scopeWith [ "needle" ] {
    needles = entry "needle" "needles" "m";
    pins = entry "needle" "pins" "p";
  };
  twoLabels = evOver twoScope;
  # The label is read through the query, the one read on every channel.
  labelOf = S.containedAs twoLabels;
  # The keys every grown record carries at the base: no label among them.
  grownKeys = [
    "_eval"
    "_kind"
    "decls"
    "id"
    "kind"
    "parent"
  ];

  # A7: the order entries compose in — `below` position of their produced kind, then label bytewise.
  orderOf = below: spawns: S.childrenIds (evWith below spawns) "h";
  four = {
    zeta = entry "needle" "zeta" "1";
    alpha = entry "thread" "alpha" "2";
    mid = entry "needle" "mid" "3";
    beta = entry "thread" "beta" "4";
  };

  # A4: an `nta` child of NTA `sub`.
  ntaKinds = mkKinds [
    (mkKind {
      nta.sub = _: id: if id == "r" then { g.k1 = [ ]; } else { };
    } "host")
  ];
  ntaScope = mkRoots {
    kinds = ntaKinds;
    parentGraph = S.graph.node "r";
    kindById.r = "host";
  };
  ntaEv = S.eval { } { children = _: _: { }; } ntaScope;
  ntaKid = S.mintNtaId {
    host = "r";
    name = "sub";
    group = "g";
    key = "k1";
  };

  # A4, nested: NTA `deep` recurses one level below `ntaKid`, so the host coordinate is an `nta` id.
  ntaNestScope = mkRoots {
    kinds = mkKinds [
      (mkKind {
        nta.sub = _: id: if id == "r" then { g.k1 = [ ]; } else { };
        nta.deep = _: id: if id == ntaKid then { g.k2 = [ ]; } else { };
      } "host")
    ];
    parentGraph = S.graph.node "r";
    kindById.r = "host";
  };
  ntaNestEv = S.eval { } { children = _: _: { }; } ntaNestScope;
  ntaNestKid = S.mintNtaId {
    host = ntaKid;
    name = "deep";
    group = "g";
    key = "k2";
  };

  # A5: roots `r` and `s`; only `r` is labelled.
  labelledRoots = mkRoots {
    parentGraph = S.graph.overlays [
      (S.graph.node "r")
      (S.graph.node "s")
    ];
    containedAs.r = "hosts";
  };
  refused = v: !(builtins.tryEval (builtins.deepSeq v v)).success;

  # K1: one host spawning one child under `needles`, keyed `key`; `ntaShapedBeside` gives the host's
  # kind an NTA `sub` whose product yields group `g` with key `other` only.
  ntaShapedWith =
    extra: key:
    S.eval { } { children = _: _: { }; } (mkRoots {
      kinds = mkKinds [
        (mkKind { } "needle")
        (mkKind (
          {
            below = [ "needle" ];
            spawns.needles = {
              produced = "needle";
              builder = _: _: {
                ${key} = {
                  decls = { };
                };
              };
            };
          }
          // extra
        ) "host")
      ];
      parentGraph = S.graph.node "h";
      kindById.h = "host";
    });
  ntaShaped = ntaShapedWith { };
  ntaShapedFull = S.mintNtaId {
    host = "h";
    name = "sub";
    group = "g";
    key = "k";
  };

  # K1, registered: root `r` of a kind declaring NTA `sub` (its product yields only `g.other`), and a
  # second root whose id spells `sub`'s identifier for `g.k`, labelled `hosts`.
  ntaImageRoot = S.mintNtaId {
    host = "r";
    name = "sub";
    group = "g";
    key = "k";
  };
  ntaImageRootEv = S.eval { } { children = _: _: { }; } (mkRoots {
    kinds = mkKinds [
      (mkKind { nta.sub = _: id: if id == "r" then { g.other = [ ]; } else { }; } "tree")
    ];
    parentGraph = S.graph.overlay (S.graph.node "r") (S.graph.node ntaImageRoot);
    kindById.r = "tree";
    kindById.${ntaImageRoot} = "tree";
    decls.r = { };
    decls.${ntaImageRoot} = { };
    containedAs.${ntaImageRoot} = "hosts";
  });

  # K3: an `nta` candidate group (`mkCandidates`), as `nta-candidates.nix` builds it over
  # `_fixtures/nta.nix`'s `raw`: group `g` holds the member `k`, complete or not, beside a closed
  # sibling group `h`.
  fx = import ./_fixtures/nta.nix { genScope = S; };
  candidateOf =
    group: key:
    S.mintNtaId {
      host = "r";
      name = "x";
      inherit group key;
    };
  candidateRun =
    incomplete:
    fx.rawRun (
      _: _: {
        g = S.mkCandidates {
          members.k = [ (fx.addr 0 [ "s" ]) ];
          inherit incomplete;
        };
        h.j = [ (fx.addr 0 [ "s" ]) ];
      }
    );
  completeCandidates = candidateRun null;
  incompleteCandidates = candidateRun "an open child";
  ntaShapedBeside = ntaShapedWith { nta.sub = _: id: if id == "h" then { g.other = [ ]; } else { }; };
in
{
  flake.tests.contained-as = {
    # ── A1: a spawned child carries its entry's label ──
    test-A1-a-spawned-child-carries-its-entrys-label = {
      expr = labelOf "h/needles/m";
      expected = "needles";
    };
    # The label rides the stamp under the internal field, beside `parent` and the kind record;
    # no published field carries it.
    test-A1-a-spawned-child-carries-its-label-only-under-the-internal-field = {
      expr = builtins.attrNames (twoLabels.node "h/needles/m");
      expected = [ "_containedAs" ] ++ grownKeys;
    };
    # ── A2: two labels of one kind on one host are two edges ──
    test-A2-two-same-kind-labels-stamp-their-own-children = {
      expr = {
        ids = S.childrenIds twoLabels "h";
        labels = map labelOf (S.childrenIds twoLabels "h");
        kinds = map (id: (twoLabels.node id).kind) (S.childrenIds twoLabels "h");
      };
      expected = {
        ids = [
          "h/needles/m"
          "h/pins/p"
        ];
        labels = [
          "needles"
          "pins"
        ];
        kinds = [
          "needle"
          "needle"
        ];
      };
    };
    # ── A3's boolean: a builder asserting the label is refused ──
    test-A3-a-builder-asserting-the-label-is-refused = {
      expr = refused (
        (evWith [ "needle" ] {
          needles = {
            produced = "needle";
            builder = _: id: {
              "${id}/x" = {
                containedAs = "asserted";
                decls = { };
              };
            };
          };
        }).node
          "h/x"
      );
      expected = true;
    };
    # The stamp's internal field is refused the same way: a builder chooses no label under any name.
    test-A3-a-builder-asserting-the-internal-label-field-is-refused = {
      expr = refused (
        (evWith [ "needle" ] {
          needles = {
            produced = "needle";
            builder = _: id: {
              "${id}/x" = {
                _containedAs = "asserted";
                decls = { };
              };
            };
          };
        }).node
          "h/x"
      );
      expected = true;
    };
    # ── A4: an `nta` child carries its NTA name ──
    test-A4-an-nta-child-carries-its-nta-name = {
      expr = S.containedAs ntaEv ntaKid;
      expected = "sub";
    };
    test-A4-a-nested-nta-child-carries-its-own-nta-name = {
      expr = [
        (S.containedAs ntaNestEv ntaKid)
        (S.containedAs ntaNestEv ntaNestKid)
      ];
      expected = [
        "sub"
        "deep"
      ];
    };
    # The label is answered, not stamped: the record keeps the base's keys.
    test-A4-an-nta-child-record-carries-no-label-field = {
      expr = builtins.attrNames (ntaEv.node ntaKid);
      expected = grownKeys;
    };
    # A decodable id that is no member is refused as `node` refuses it, never answered its name.
    test-A4-a-non-member-nta-id-is-refused-like-node = {
      expr =
        let
          ghost = S.mintNtaId {
            host = "r";
            name = "sub";
            group = "g";
            key = "nope";
          };
        in
        [
          (refused (ntaEv.node ghost))
          (refused (S.containedAs ntaEv ghost))
        ];
      expected = [
        true
        true
      ];
    };
    # ── A5: a root carries the label `mkRoots` gives it, and only that root ──
    test-A5-the-query-answers-a-roots-label-and-null-beside-it = {
      expr =
        let
          ev = S.eval { } { children = _: _: { }; } labelledRoots;
        in
        [
          (S.containedAs ev "r")
          (S.containedAs ev "s")
        ];
      expected = [
        "hosts"
        null
      ];
    };
    test-A5-a-labelled-root-record-carries-no-label-field = {
      expr = [
        (labelledRoots.nodes.r ? containedAs)
        (labelledRoots.nodes.s ? containedAs)
      ];
      expected = [
        false
        false
      ];
    };
    # K2: the query takes no scope, so a label is the evaluation's own. Two evaluations over two
    # scopes on the same roots with different labels each answer their own scope's label.
    test-A5-each-evaluation-answers-its-own-scopes-label = {
      expr =
        let
          over =
            l:
            S.eval { } { children = _: _: { }; } (mkRoots {
              parentGraph = S.graph.overlays [
                (S.graph.node "r")
                (S.graph.node "s")
              ];
              containedAs.r = l;
            });
        in
        [
          (S.containedAs (over "hosts") "r")
          (S.containedAs (over "other") "r")
        ];
      expected = [
        "hosts"
        "other"
      ];
    };
    test-A5-a-scope-declaring-no-label-carries-no-field = {
      expr = (mkRoots { parentGraph = S.graph.node "r"; }).nodes.r ? containedAs;
      expected = false;
    };
    # The scope carries no map, labelled or not: the label rides the root it names.
    test-A5-a-labelled-scope-carries-no-map = {
      expr = builtins.attrNames labelledRoots;
      expected = [
        "kinds"
        "nodeOrder"
        "nodes"
      ];
    };
    test-A5-a-label-naming-no-vertex-is-refused = {
      expr = refused (mkRoots {
        parentGraph = S.graph.node "r";
        containedAs.nowhere = "hosts";
      });
      expected = true;
    };
    # ── K1: the channel is decided by membership, never by an id's spelling ──
    # A spawned child whose builder-chosen key is spelled like part of an `nta` identifier under its
    # own host is a spawned child: `node` serves it so, and its label is its entry's. A key spelling a
    # whole `nta` identifier is refused at the spawn (`tests-error.nix`, `contained-as-refusals`), so
    # the query has nothing to answer for it.
    test-K1-an-nta-shaped-spawned-key-answers-its-entry-label = {
      expr = [
        (S.containedAs (ntaShaped "nta:1:h3:sub") "nta:1:h3:sub")
        (refused (S.containedAs (ntaShaped ntaShapedFull) ntaShapedFull))
      ];
      expected = [
        "needles"
        true
      ];
    };
    # A REGISTERED root whose id is in the `nta` image, decoding to a host whose kind declares that
    # NTA with no such member: the product does not carry it, so `node` answers it from the roots and
    # the query answers the label its producer stamped, never the NTA name its spelling names.
    test-K1-a-registered-root-in-the-nta-image-answers-its-root-label = {
      expr = [
        (S.containedAs ntaImageRootEv ntaImageRoot)
        (ntaImageRootEv.node ntaImageRoot).id
      ];
      expected = [
        "hosts"
        ntaImageRoot
      ];
    };
    # The same keys where the host's kind declares the NTA the key names: the partial spelling is
    # no `nta` identifier, and the whole one, absent from the host's product, is refused as `node`
    # refuses it.
    test-K1-an-nta-shaped-spawned-key-beside-that-nta-follows-node = {
      expr =
        let
          full = S.mintNtaId {
            host = "h";
            name = "sub";
            group = "g";
            key = "k";
          };
        in
        [
          (S.containedAs (ntaShapedBeside "nta:1:h3:sub") "nta:1:h3:sub")
          (refused ((ntaShapedBeside full).node full))
          (refused (S.containedAs (ntaShapedBeside full) full))
        ];
      expected = [
        "needles"
        true
        true
      ];
    };
    # ── K3: a candidate group's member is an `nta` child wherever `node` serves it ──
    # Membership is the group's `members`, as `ntaMember` reads it: a member of an incomplete group,
    # which `node` serves, answers its NTA name rather than the group's enumeration refusal; a key
    # the group does not hold is refused as `node` refuses it.
    test-K3-a-candidate-groups-member-answers-its-nta-name-as-node-serves-it = {
      expr = [
        (S.containedAs completeCandidates (candidateOf "g" "k"))
        (S.containedAs incompleteCandidates (candidateOf "g" "k"))
        (refused (S.containedAs incompleteCandidates (candidateOf "g" "other")))
        (S.containedAs incompleteCandidates (candidateOf "h" "j"))
      ];
      expected = [
        "x"
        "x"
        true
        "x"
      ];
    };
    # ── A6's booleans: the retired kind-keyed form, and a malformed entry ──
    test-A6-the-retired-kind-keyed-form-is-refused = {
      expr = refused (
        mkKind {
          below = [ "needle" ];
          spawns.needle = leafAt "needle" "m";
        } "host"
      );
      expected = true;
    };
    test-A6-an-entry-with-a-third-field-is-refused = {
      expr = refused (
        mkKind {
          below = [ "needle" ];
          spawns.needles = entry "needle" "needles" "m" // {
            extra = null;
          };
        } "host"
      );
      expected = true;
    };
    # ── A7: below order across kinds, label order within one; 2, 3 and 4 entries, both orders ──
    test-A7-two-entries-of-one-kind-order-by-label = {
      expr = orderOf [ "needle" ] {
        pins = entry "needle" "pins" "1";
        needles = entry "needle" "needles" "2";
      };
      expected = [
        "h/needles/2"
        "h/pins/1"
      ];
    };
    test-A7-three-entries-follow-below-then-label = {
      expr = {
        nt = orderOf [ "needle" "thread" ] (builtins.removeAttrs four [ "beta" ]);
        tn = orderOf [ "thread" "needle" ] (builtins.removeAttrs four [ "beta" ]);
      };
      expected = {
        nt = [
          "h/mid/3"
          "h/zeta/1"
          "h/alpha/2"
        ];
        tn = [
          "h/alpha/2"
          "h/mid/3"
          "h/zeta/1"
        ];
      };
    };
    test-A7-four-entries-follow-below-then-label = {
      expr = {
        nt = orderOf [ "needle" "thread" ] four;
        tn = orderOf [ "thread" "needle" ] four;
      };
      expected = {
        nt = [
          "h/mid/3"
          "h/zeta/1"
          "h/alpha/2"
          "h/beta/4"
        ];
        tn = [
          "h/alpha/2"
          "h/beta/4"
          "h/mid/3"
          "h/zeta/1"
        ];
      };
    };
  };
}
