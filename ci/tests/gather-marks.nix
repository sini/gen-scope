# GATHERING FROM CHILDREN AND SIBLINGS HONOURS BOUNDARY MARKS.
#
# `collectionAttr`'s "children" and "siblings" modes gather over containment edges, child → parent,
# letter `parent`. The CHILD authors that edge, so the child's marks decide it, whichever way it is
# read (ADR-0026); a sibling is read up the asker's edge and down the sibling's. An edge is followed
# only if EVERY mark at its source admits the letter. The listings (`childrenIds`, `siblings`) report
# the tree as built and read no mark, and a function passed as `traverse` is a raw gather.
#
# The graph: root `top`; `p` under `top`; `c m a f o` under `p`, listed in that order. `m` admits
# nothing, `f` refuses `parent`, `o` admits only `parent`. Every refusal's TEXT is pinned in
# `../tests-error/calculus-and-resolution.nix`, `walks-through-resolve`.
{
  lib,
  genScope,
  genGraph,
  ...
}:
let
  inherit (genScope)
    collectionAttr
    childrenIds
    siblings
    mkKind
    mkKinds
    mintNtaId
    ;

  shut = {
    name = "shut";
    admits = _: false;
  };
  noParent = {
    name = "no-parent";
    admits = l: l != "parent";
  };
  onlyParent = {
    name = "only-parent";
    admits = l: l == "parent";
  };
  witnessMarks = {
    m = [ shut ];
    f = [ noParent ];
    o = [ onlyParent ];
  };
  baseParents = {
    top = null;
    p = "top";
    c = "p";
    m = "p";
    a = "p";
    f = "p";
    o = "p";
  };
  baseLists = {
    top = [ "p" ];
    p = [
      "c"
      "m"
      "a"
      "f"
      "o"
    ];
  };

  # `build { parents; lists; marks; declareMarks; opts; }` — the evaluation of a hand-listed tree:
  # `parents` is each node's `.parent`, `lists` each node's `children` list in order, `marks` each
  # node's marks (none where absent).
  build =
    {
      parents ? baseParents,
      lists ? baseLists,
      marks ? { },
      declareMarks ? true,
      opts ? { },
    }:
    let
      ids = builtins.attrNames parents;
      roots = genScope.mkRoots {
        parentGraph = genScope.graph.overlays (
          map (
            id:
            if parents.${id} == null then
              genScope.graph.node id
            else
              genScope.graph.edge {
                from = id;
                to = parents.${id};
              }
          ) ids
        );
        importGraph = genScope.graph.empty;
        decls = builtins.listToAttrs (map (id: lib.nameValuePair id { }) ids);
        kindById = { };
      };
    in
    genScope.eval ({ parseParent = id: parents.${id} or null; } // opts) (
      {
        children =
          _: id:
          map (c: {
            name = c;
            value = roots.nodes.${c};
          }) (lists.${id} or [ ]);
        imports = _: _: [ ];
        gc = collectionAttr { } "children" (_: id: id);
        gs = collectionAttr { } "siblings" (_: id: id);
        raw = collectionAttr { } childrenIds (_: id: id);
        inbound =
          self: id:
          map (x: x.node)
            (genScope.resolve {
              wf = genScope.wellFormed {
                alphabet = [ "parent" ];
                expression = "parent";
              };
              dataFilter = _: true;
              direction = "inbound";
            } self id).answers;
      }
      // lib.optionalAttrs declareMarks { marks = _: id: marks.${id} or [ ]; }
    ) roots;

  marked = build { marks = witnessMarks; };
  plain = build { };
  sorted = builtins.sort builtins.lessThan;
  didThrow = e: !(builtins.tryEval (builtins.deepSeq e null)).success;

  # G13: `t` under `p`, listed last, carrying two marks: the first admits `parent`, the second
  # refuses it; and the same two swapped.
  withT =
    tMarks:
    build {
      parents = baseParents // {
        t = "p";
      };
      lists = baseLists // {
        p = baseLists.p ++ [ "t" ];
      };
      marks = witnessMarks // {
        t = tMarks;
      };
    };
  tFirst = withT [
    onlyParent
    noParent
  ];
  tSwapped = withT [
    noParent
    onlyParent
  ];

  # G7: a gather from children and an inbound `parent` resolution, compared as sets at every node, on
  # a graph whose lists agree with `.parent`.
  agreesEverywhere =
    ev: ids: builtins.all (id: sorted (ev.get id "gc") == sorted (ev.get id "inbound")) ids;
  baseIds = builtins.attrNames baseParents;

  # G9: enumerated and deferred `nta` children of root `r`; the mark shuts `k1`.
  ntaFx = import ./_fixtures/nta.nix { inherit genScope; };
  hostKind = mkKind {
    nta = {
      sub =
        _: id:
        if id == "r" then
          {
            g = {
              k1 = [ ];
              k2 = [ ];
            };
          }
        else
          { };
      next = _: id: if id == "r" then { g.k = [ ]; } else { };
    };
    ntaOnDemand = [ "next" ];
  } "host";
  ntaId =
    name: key:
    mintNtaId {
      host = "r";
      inherit name key;
      group = "g";
    };
  k1 = ntaId "sub" "k1";
  k2 = ntaId "sub" "k2";
  nextChild = ntaId "next" "k";
  ntaEval =
    marks:
    genScope.eval { } {
      children = _: _: { };
      imports = _: _: [ ];
      marks = _: id: marks.${id} or [ ];
      gc = collectionAttr { } "children" (_: id: id);
      gs = collectionAttr { } "siblings" (_: id: id);
    } (ntaFx.scopeOf (mkKinds [ hostKind ]) (ntaFx.root "host" { }));
in
{
  flake.tests.gather-marks = {
    # ── G1 to G3: THE WITNESS ──
    test-G1-children-drop-a-child-whose-marks-refuse-parent = {
      expr = marked.get "p" "gc";
      expected = [
        "c"
        "a"
        "o"
      ];
    };
    test-G2-siblings-drop-the-siblings-whose-marks-refuse-parent = {
      expr = marked.get "a" "gs";
      expected = [
        "c"
        "o"
      ];
    };
    test-G3-a-shut-asker-has-no-siblings = {
      expr = {
        m = marked.get "m" "gs";
        f = marked.get "f" "gs";
      };
      expected = {
        m = [ ];
        f = [ ];
      };
    };

    # ── G4, G5: CONTROLS ──
    test-G4-no-marks-gathers-the-list-in-order = {
      expr = {
        children = plain.get "p" "gc";
        siblings = plain.get "a" "gs";
      };
      expected = {
        children = [
          "c"
          "m"
          "a"
          "f"
          "o"
        ];
        siblings = [
          "c"
          "m"
          "f"
          "o"
        ];
      };
    };
    test-G5-the-hosts-own-mark-changes-no-child-gather = {
      expr = (build { marks.p = [ shut ]; }).get "p" "gc";
      expected = plain.get "p" "gc";
    };

    # ── G6: THE LISTINGS AND A RAW GATHER READ NO MARK ──
    test-G6-listings-and-a-raw-gather-are-unchanged-under-marks = {
      expr = {
        childrenIds = childrenIds marked "p";
        siblings = siblings marked "a";
        raw = marked.get "p" "raw";
      };
      expected = {
        childrenIds = [
          "c"
          "m"
          "a"
          "f"
          "o"
        ];
        siblings = [
          "c"
          "m"
          "f"
          "o"
        ];
        raw = [
          "c"
          "m"
          "a"
          "f"
          "o"
        ];
      };
    };

    # ── G7: ONE MARK RULE, TWO READERS ──
    test-G7-the-gather-and-an-inbound-resolution-agree-as-sets = {
      expr = {
        unmarked = agreesEverywhere plain baseIds;
        marked = agreesEverywhere marked baseIds;
        twoMarks = agreesEverywhere tFirst (baseIds ++ [ "t" ]);
        twoMarksSwapped = agreesEverywhere tSwapped (baseIds ++ [ "t" ]);
      };
      expected = {
        unmarked = true;
        marked = true;
        twoMarks = true;
        twoMarksSwapped = true;
      };
    };
    # Its live control: the two readers are not trivially equal. The raw gather keeps `m`, which the
    # inbound resolution withholds.
    test-G7-control-a-raw-gather-disagrees-with-the-resolution = {
      expr = sorted (marked.get "p" "raw") == sorted (marked.get "p" "inbound");
      expected = false;
    };

    # ── G8: A LISTED CHILD WHOSE `.parent` IS ANOTHER NODE, OR NONE ──
    # Refused in both modes; the listing still serves it.
    test-G8-a-child-listed-under-another-parent-is-refused-in-both-modes = {
      expr =
        let
          ev =
            x:
            build {
              parents = {
                top = null;
                p = "top";
                a = "p";
                x = x;
              };
              lists = {
                top = [ "p" ];
                p = [
                  "a"
                  "x"
                ];
              };
            };
        in
        {
          otherChildren = didThrow ((ev "top").get "p" "gc");
          otherSiblings = didThrow ((ev "top").get "a" "gs");
          noneChildren = didThrow ((ev null).get "p" "gc");
          noneSiblings = didThrow ((ev null).get "a" "gs");
          listing = childrenIds (ev "top") "p";
        };
      expected = {
        otherChildren = true;
        otherSiblings = true;
        noneChildren = true;
        noneSiblings = true;
        listing = [
          "a"
          "x"
        ];
      };
    };

    # ── G9: `nta` CHILDREN ──
    # The enumerated `sub` children are listed and their marks are honoured; the deferred `next`
    # child is not listed, so it is not gathered; asked from it, the siblings are the listed children.
    test-G9-enumerated-nta-marks-are-honoured-and-deferred-children-are-not-listed = {
      expr = {
        marked = (ntaEval { ${k1} = [ shut ]; }).get "r" "gc";
        fromDeferred = (ntaEval { ${k1} = [ shut ]; }).get nextChild "gs";
        unmarked = (ntaEval { }).get "r" "gc";
      };
      expected = {
        marked = [ k2 ];
        fromDeferred = [ k2 ];
        unmarked = [
          k1
          k2
        ];
      };
    };

    # ── G10: A BODY DECLARING ONLY ITS CHILDREN ──
    # Not a resolution: the gather reads no ancestor the body did not declare.
    test-G10-a-body-declaring-only-its-children-is-served = {
      expr =
        (build {
          opts.declaredDependencies = genGraph.mkDeclaredEdges {
            p = map (genGraph.mkNodeRef (_: true)) baseLists.p;
          };
        }).get
          "p"
          "gc";
      expected = baseLists.p;
    };

    # ── G11: NO FALLBACK FOR AN UNDECLARED `marks` ──
    test-G11-undeclared-marks-are-refused-at-host-leaf-and-root = {
      expr =
        let
          ev = build { declareMarks = false; };
        in
        {
          host = didThrow (ev.get "p" "gc");
          leaf = didThrow (ev.get "c" "gc");
          root = didThrow (ev.get "top" "gc");
          rootSiblings = didThrow (ev.get "top" "gs");
          leafSiblings = didThrow (ev.get "c" "gs");
          listing = childrenIds ev "p";
        };
      expected = {
        host = true;
        leaf = true;
        root = true;
        rootSiblings = true;
        leafSiblings = true;
        listing = baseLists.p;
      };
    };

    # ── G12: THE ONE-EDGE READER IS NOT PUBLISHED ──
    test-G12-the-mark-reader-is-not-published = {
      expr = {
        admitsEdge = genScope ? admitsEdge;
        nodeMarks = genScope ? nodeMarks;
        resolve = genScope ? resolve;
      };
      expected = {
        admitsEdge = false;
        nodeMarks = false;
        resolve = true;
      };
    };

    # ── G13: EVERY MARK MUST ADMIT ──
    test-G13-a-child-with-one-admitting-and-one-refusing-mark-is-dropped = {
      expr =
        map
          (ev: {
            children = ev.get "p" "gc";
            siblings = ev.get "a" "gs";
            asAsker = ev.get "t" "gs";
          })
          [
            tFirst
            tSwapped
          ];
      expected = builtins.genList (_: {
        children = [
          "c"
          "a"
          "o"
        ];
        siblings = [
          "c"
          "o"
        ];
        asAsker = [ ];
      }) 2;
    };

    # ── G14: A NODE WHOSE `.parent` IS `p` BUT WHICH `p` DOES NOT LIST ──
    # Not gathered, silently, as before; an inbound `parent` resolution returns it.
    test-G14-an-unlisted-child-is-not-gathered-and-the-inbound-resolution-returns-it = {
      expr =
        let
          ev = build {
            parents = baseParents // {
              u = "p";
            };
          };
        in
        {
          gathered = builtins.elem "u" (ev.get "p" "gc");
          inbound = builtins.elem "u" (ev.get "p" "inbound");
        };
      expected = {
        gathered = false;
        inbound = true;
      };
    };
  };
}
