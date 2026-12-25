{
  lib,
  genScope,
  genPreludeLib,
  genGraph,
  ...
}:
let
  H = import ./_helpers.nix { inherit genScope genPreludeLib; };
  inherit (H)
    exactly
    refusals
    chain
    selfFunctor
    five
    applicable
    bound
    caught
    ;
in
{
  # ── THE CALCULUS'S REFUSAL TABLE, each row's text to the byte ──
  # The plants are `tests/_fixtures/calculus-refusals.nix`'s, shared with `tests/calculus.nix`, which
  # holds catchability and the unplanted twins. Row 18 is the edge read's OWN text: the calculus
  # never catches an edge read, so what reaches the caller is what the attribute threw.
  config.flake.testsError.calculus-refusals =
    let
      R = import ../tests/_fixtures/calculus-refusals.nix { inherit lib genScope; };
      pin = row: msg: {
        expr = builtins.deepSeq R.${row}.plant R.${row}.plant;
        expectedError = {
          type = "ThrownError";
          msg = exactly msg;
        };
      };
    in
    lib.mapAttrs'
      (row: msg: {
        name = "test-${row}";
        value = pin row msg;
      })
      {
        "row1-malformed-expression" = ''gen-scope.regex.parse: expected a label or '(' (in "a (")'';
        "row2-longer-than-maxLength" =
          ''gen-scope.regex.parse: pattern length 5 exceeds the stated cap of 3 characters; past it the parser's recursion meets the evaluator's call-depth ceiling, an abort tryEval cannot catch (lower the cap with parseWith { maxLength; } when calling from deep in a stack) (in "a b a")'';
        "row3-unknown-wellFormed-option" = (
          refusals.unknownOption "gen-scope.wellFormed" [ "alphabet" "expression" "maxLength" ] "depth"
        );
        "row4-not-a-constructor-term" =
          "gen-scope.regex: this value was not built by the regex constructors (eps, empty, any, lit, seq, alt, star, opt, plus, deriv, parse), so it has no canonical key";
        "row5-duplicate-letter" = "gen-scope.labelOrder: alphabet lists the letter 'a' more than once";
        "row5-letter-not-a-string" =
          "gen-scope.wellFormed: alphabet carries a int where a letter (a string) belongs";
        "row5-letter-outside-the-alphabet" =
          ''gen-scope.wellFormed: the expression names 'c', which is not a letter of the alphabet (["a","b"]); a path expression ranges over L and a name outside it would match nothing and say nothing'';
        "row5-reserved-letter" =
          "gen-scope.wellFormed: alphabet carries the reserved letter '$' — `_` is the any-label wildcard of the path-expression grammar and `$` the extended label marking the end of a path (van Antwerpen 2018 Fig. 1); neither can also name an edge";
        "row7-endOfPath-not-an-int" =
          "gen-scope.labelOrder: endOfPath must be an int; it is the rank of the extended label `$` and decides whether stopping outranks continuing";
        "row7-foreign-letter" =
          ''gen-scope.labelOrder: layers rank 'c', which is not a letter of the alphabet (["a","b"])'';
        "row7-label-outside-L-hat" = ''gen-scope.labelOrder: 'c' is not a label of L̂ (["a","b"], or `$`)'';
        "row7-layers-not-a-list-of-lists" =
          "gen-scope.labelOrder: layers must be a list of lists — each inner list is one rank, and two letters sharing a rank are incomparable, which is how a strict PARTIAL order is declared";
        "row7-step-without-to" =
          "gen-scope.labelOrder: pathPrecedes: step 0 has no `to`; a step is `{ label; from; to; }`, and the order reads the target scope at an equal label";
        "row7-step-without-label" =
          "gen-scope.labelOrder: pathPrecedes: step 0 is a set without `label`; a step is `{ label; from; to; }`";
        "row7-paths-from-two-origins" =
          ''gen-scope.labelOrder: pathPrecedes: the two paths start at different scopes ("s", "t"); Fig. 1 orders two paths from one origin only'';
        "row7-unranked-letter" =
          "gen-scope.labelOrder: letter 'b' is not ranked; the label order is total over the alphabet, and an unranked letter would otherwise take a default rank nobody declared";
        "row8-dataFilter-missing" = (
          refusals.missingField "gen-scope.resolve" [ "wf" "dataFilter" ] "dataFilter"
        );
        "row8-wf-missing" = (refusals.missingField "gen-scope.resolve" [ "wf" "dataFilter" ] "wf");
        "row9-visible-without-a-key" =
          ''gen-scope.resolve: mode "visible" requires a competition key, and it is never defaulted (ADR-0024 ruling 3): state `group = "k";` (a declared constant, lazy in shadowed data) or `groupBy = ans: …;` (a function of the answer, strict); a caller wanting the per-node reading states `groupBy = ans: ans.node;` explicitly'';
        "rowG1-group-and-groupBy" =
          "gen-scope.resolve: `group` and `groupBy` are both given; state exactly one competition key: `group`, a declared constant read before any datum (lazy in shadowed data), or `groupBy`, a function of the answer (strict: it forces every candidate it groups)";
        "rowG1-group-beside-a-null-groupBy" =
          "gen-scope.resolve: `group` and `groupBy` are both given; state exactly one competition key: `group`, a declared constant read before any datum (lazy in shadowed data), or `groupBy`, a function of the answer (strict: it forces every candidate it groups)";
        "rowG2-group-not-a-string" =
          "gen-scope.resolve: group is a int, not a string; `group` is the competition key as a declared constant (a key computed from the answer is `groupBy`)";
        "rowG3-group-outside-visible" =
          ''gen-scope.resolve: `group` is read only by mode "visible", and the mode is "witnesses"'';
        "rowG4-single-asks-another-group" =
          ''gen-scope.resolve: `single` is asked for group "y", but this resolution declares `group = "x"`: every candidate is in that one group, so any other name would answer null as if nothing were declared'';
        "rowG5-order-omits-a-wf-letter" =
          ''gen-scope.resolve: `order` does not rank 'imports', a letter of `wf`'s alphabet (["e","imports"]); mode "visible" ranks every letter the walk can step, so the label order must be total over the walk's alphabet'';
        "row10-groupBy-outside-visible" =
          ''gen-scope.resolve: `groupBy` is read only by mode "visible", and the mode is "witnesses"'';
        "row10-order-outside-visible" =
          ''gen-scope.resolve: `order` is read only by mode "visible", and the mode is "reachable"'';
        "row10-unknown-mode" =
          ''gen-scope.resolve: unknown mode "all" (one of ["reachable","witnesses","visible"])'';
        "row10-unknown-option" = (
          refusals.unknownOption "gen-scope.resolve" [
            "wf"
            "dataFilter"
            "mode"
            "order"
            "groupBy"
            "group"
            "bound"
            "direction"
          ] "follow"
        );
        "row10-unknown-direction" =
          ''gen-scope.resolve: unknown direction "sideways" (one of ["outbound","inbound"])'';
        "row10-visible-without-order" =
          ''gen-scope.resolve: mode "visible" requires `order`, a `labelOrder` value (<l over the alphabet, with `$`'s rank)'';
        "row11-admits-not-a-bool" =
          ''gen-scope.resolve: a mark's admits at node "a" on the label "e" returned a int, not a bool'';
        "row11-admits-not-callable" =
          (genGraph.key "gen-scope").notA "resolve" ''a mark's admits (`marks` of node "a")''
            "a function returning a bool"
            1;
        "row11-dataFilter-not-callable" =
          (genGraph.key "gen-scope").notA "resolve" "dataFilter" "a function returning a datum or null"
            1;
        "row11-groupBy-not-a-string" =
          ''gen-scope.resolve: groupBy on the answer at "b" returned a int, not a string, the answer's competition key'';
        "row11-groupBy-not-callable" =
          (genGraph.key "gen-scope").notA "resolve" "groupBy"
            "a function returning a string, the answer's competition key"
            "";
        "row12-from-not-a-node-id" = (genGraph.key "gen-scope").notAnIdentifier "resolve" 1;
        "row13-edge-attribute-not-a-list" =
          ''gen-scope.resolve: node "a", letter 'e': the edge attribute is a string, not a list of node ids'';
        "row13-edge-target-not-a-string" =
          ''gen-scope.resolve: node "a", letter 'e': an edge target is a int, not a node id (a string)'';
        "row14-mark-with-no-admits" =
          ''gen-scope.resolve: the `marks` of node "a" carry a mark with no admits, not a mark { name; admits; }'';
        "row14-mark-with-no-name" =
          ''gen-scope.resolve: node "a" carries a mark with no name; `withheld` reports a mark by its name'';
        "row14-marks-not-a-list" =
          ''gen-scope.resolve: the `marks` of node "a" is a set, not a list of marks { name; admits; }'';
        "row15-ambiguity" =
          ''gen-scope.resolve: group "x" has more than one visible declaration, from ["b","c"]. That is an AMBIGUITY in the sense of Neron et al. 2015 (Fig. 3 rule (V); §2.2 Duplicate Declarations) — two declaration occurrences for one read. `single` answers with one declaration or REFUSES; read the group's `answers` to see every one'';
        "row16-parent-cycle" =
          ''gen-scope.resolve: node "a" is on a parent cycle: containment is a tree, and a parent chain that returns to itself is malformed data, not a scope to walk'';
        "row16-parent-cycle-inbound" =
          ''gen-scope.resolve: node "root" is on a parent cycle: containment is a tree, and a parent chain that returns to itself is malformed data, not a scope to walk'';
        "row16-parent-cycle-inbound-above" =
          ''gen-scope.resolve: node "s" is on a parent cycle: containment is a tree, and a parent chain that returns to itself is malformed data, not a scope to walk'';
        "row16-parent-cycle-inbound-marked" =
          ''gen-scope.resolve: node "r" is on a parent cycle: containment is a tree, and a parent chain that returns to itself is malformed data, not a scope to walk'';
        "row18-edge-read-refusal-propagates" = "planted: the edge read's own refusal";
        "row19-no-marks" =
          "gen-scope: node 'a' is read for its boundary marks, but this evaluation declares no `marks` attribute — a scope that declares no boundary mark; `_: _: [ ]` states none. An absent mark is never read as an open floor (ADR-0026).";
        "row19-no-marks-inbound" =
          "gen-scope: node 'a' is read for its boundary marks, but this evaluation declares no `marks` attribute — a scope that declares no boundary mark; `_: _: [ ]` states none. An absent mark is never read as an open floor (ADR-0026).";
        "row20-undeclared-letter" =
          "gen-scope: node 'a' is read for the edges of letter 'l1', but this evaluation declares no `edges-l1` attribute; an undeclared letter is refused rather than read as no edges (declare `edges-l1`, answering `[ ]` where a node has none).";
        "row21-reserved-lifted-label" =
          ''gen-scope.mkRoots: `edgeGraphs` carries reserved label(s) ["imports"]: 'imports' is the calculus's import letter, whose edges arrive as the `importGraph` argument. A reserved label is this library's own name for a relation it privileges, and `edgeGraphs` does not extend to it — supply those edges as the argument named, or relabel them.'';
      }
    # `dataFilter` is a `callableAt` door shared with `bound`, a mark's `admits` and `groupBy`
    # (gen-graph's key former under this library's name): what Nix can apply is admitted there.
    // (
      let
        ev =
          genScope.eval { parseParent = _: null; }
            {
              children = _: _: { };
              imports = _: _: [ ];
              marks = _: _: [ ];
              edges-e = _: id: if id == "a" then [ "b" ] else [ ];
            }
            (
              genScope.mkRoots {
                parentGraph = genScope.graph.nodes [
                  "a"
                  "b"
                ];
                decls.b.x = "vb";
              }
            );
        filterBy =
          dataFilter:
          (genScope.resolve {
            wf = genScope.wellFormed {
              alphabet = [ "e" ];
              expression = "e?";
            };
            inherit dataFilter;
          } ev "a").answers;
        x = n: n.decls.x or null;
        refused = expr: msg: {
          expr = builtins.deepSeq expr expr;
          expectedError = {
            type = "ThrownError";
            msg = exactly msg;
          };
        };
      in
      {
        test-a-dataFilter-functor-returning-a-non-function-is-refused-by-name = refused (filterBy five) "gen-scope.resolve: dataFilter is a set, not a function returning a datum or null";
        test-a-dataFilter-functor-returning-a-non-function-is-catchable = caught (filterBy five);
        test-a-self-returning-dataFilter-is-refused-naming-the-bound = refused (filterBy selfFunctor) "gen-scope.resolve: dataFilter is ${bound}, not a function returning a datum or null";
        test-a-33-level-dataFilter-is-refused-naming-the-bound = refused (filterBy (chain 33 x)) "gen-scope.resolve: dataFilter is ${bound}, not a function returning a datum or null";
        test-applicable-dataFilters-are-served-as-their-lambda = {
          expr = map filterBy (applicable x);
          expected = builtins.genList (_: filterBy x) 4;
        };
      }
    );

  # ── RESOLUTION STAYS LAZY IN DATA IT SHADOWS: what must STILL throw ──
  # Laziness is not skipping: an ancestor that IS the answer is forced (L4), and a key that reads the
  # datum is the strict form, forcing every candidate it groups (L5). The answers are
  # `tests/lazy-shadowing.nix`'s; the fixtures `tests/_fixtures/lazy-shadowing.nix`'s.
  # The walk's spine is lazy too: the shadowed scope's edges answer in
  # `tests/lazy-shadowing.nix`; here, under the strict key they are forced, and a parent cycle whose
  # every field the selection reads is refused under `group`, under either rank order.
  config.flake.testsError.lazy-shadowing =
    let
      F = import ../tests/_fixtures/lazy-shadowing.nix { inherit lib genScope; };
      forced = expr: msg: {
        inherit expr;
        expectedError = {
          type = "ThrownError";
          msg = exactly msg;
        };
      };
    in
    {
      test-L4-an-unset-nearer-scope-forces-the-ancestor-inherit = forced (F.inherit' F.unset) "ANCESTOR-DATUM-FORCED";
      test-L4-an-unset-nearer-scope-forces-the-ancestor-group = forced (F.group F.unset) "ANCESTOR-DATUM-FORCED";
      test-L5-a-data-reading-key-is-strict = forced (F.dataKey F.shadowing) "ANCESTOR-DATUM-FORCED";
      test-L5-a-data-reading-key-forces-the-shadowed-spine = forced (F.dataKey F.edgeForcing) "ANCESTOR-EDGE-FORCED";
      test-D9-a-parent-cycle-the-selection-walks-is-refused-under-group = forced (F.group F.cycleMet) ''gen-scope.resolve: node "a" is on a parent cycle: containment is a tree, and a parent chain that returns to itself is malformed data, not a scope to walk'';
      test-D9-a-parent-cycle-the-selection-reads-is-refused-imports-first =
        forced
          (F.cycleReadUnder [
            [ "imports" ]
            [ "parent" ]
          ])
          ''gen-scope.resolve: node "p" is on a parent cycle: containment is a tree, and a parent chain that returns to itself is malformed data, not a scope to walk'';
      test-D9-a-parent-cycle-the-selection-reads-is-refused-parent-first =
        forced
          (F.cycleReadUnder [
            [ "parent" ]
            [ "imports" ]
          ])
          ''gen-scope.resolve: node "p" is on a parent cycle: containment is a tree, and a parent chain that returns to itself is malformed data, not a scope to walk'';
      test-kid-order-a-subtree-datum-before-a-later-leaf-datum = forced (builtins.deepSeq F.orderNonLeafFirst F.orderNonLeafFirst) "EARLIER-DATUM-FORCED";
      test-kid-order-a-leaf-datum-before-a-later-leaf-edge = forced (builtins.deepSeq F.orderLeafEdges F.orderLeafEdges) "EARLIER-DATUM-FORCED";
      test-kid-order-a-leaf-datum-before-a-later-subtree-edge = forced (builtins.deepSeq F.orderNonLeafEdges F.orderNonLeafEdges) "EARLIER-DATUM-FORCED";
      test-kid-order-a-subtree-datum-before-a-later-leaf-edge = forced (builtins.deepSeq F.orderSubtreeThenLeafEdges F.orderSubtreeThenLeafEdges) "EARLIER-DATUM-FORCED";
      test-D9-a-parent-cycle-through-a-batched-leaf-is-refused = forced (builtins.deepSeq F.cycleBatched F.cycleBatched) ''gen-scope.resolve: node "a" is on a parent cycle: containment is a tree, and a parent chain that returns to itself is malformed data, not a scope to walk'';
    };

  # ── THE FOUR COLLECTION WALKS ARE RESOLUTIONS: what they refuse ──
  # Each walk refuses where `resolve` refuses: a parent cycle is malformed containment (D9), the
  # retired recursion state `_visited` is not an option, and a label that is not a string is not a
  # letter. The answering cells and the scopes are `tests/walks-through-resolve.nix` and
  # `tests/_fixtures/walks-through-resolve.nix`.
  config.flake.testsError.walks-through-resolve =
    let
      F = import ../tests/_fixtures/walks-through-resolve.nix { inherit genScope; };
      records = import ../tests/_fixtures/records.nix { inherit genScope; };
      refused = expr: msg: {
        expr = builtins.deepSeq expr expr;
        expectedError = {
          type = "ThrownError";
          msg = exactly msg;
        };
      };
      cycle = ''gen-scope.resolve: node "a" is on a parent cycle: containment is a tree, and a parent chain that returns to itself is malformed data, not a scope to walk'';
      v = n: n.decls.v or null;
      # The "children" and "siblings" gathers (`tests/gather-marks.nix` holds the answering cells): a
      # hand-listed tree, `p` under `top`, listing `a` and `x`.
      gatherTree =
        {
          parents,
          declareMarks ? true,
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
          lists = {
            top = [ "p" ];
            p = builtins.filter (c: parents ? ${c}) [
              "a"
              "x"
            ];
          };
        in
        genScope.eval { parseParent = id: parents.${id} or null; } (
          {
            children =
              _: id:
              map (c: {
                name = c;
                value = roots.nodes.${c};
              }) (lists.${id} or [ ]);
            imports = _: _: [ ];
            gc = genScope.collectionAttr { } "children" (_: id: id);
            gs = genScope.collectionAttr { } "siblings" (_: id: id);
          }
          // lib.optionalAttrs declareMarks { marks = _: _: [ ]; }
        ) roots;
      listedUnder =
        x:
        gatherTree {
          parents = {
            top = null;
            p = "top";
            a = "p";
            inherit x;
          };
        };
      noMarks = gatherTree {
        declareMarks = false;
        parents = {
          top = null;
          p = "top";
          a = "p";
        };
      };
      listedElsewhere =
        who:
        "gen-scope.collectionAttr: node 'p' lists 'x' among its children, but the parent of 'x' is ${who}; a gather reads the marks of the edge from the child to its parent, and there is none to 'p'. Select by `.parent`, or gather a raw list by passing a function as `traverse`";
      undeclaredMarks =
        id:
        "gen-scope: node '${id}' is read for its boundary marks, but this evaluation declares no `marks` attribute — a scope that declares no boundary mark; `_: _: [ ]` states none. An absent mark is never read as an open floor (ADR-0026).";
    in
    {
      # G8: a listed child whose `.parent` is another node, or none, refused by name in both modes.
      test-G8-children-refuses-a-child-listed-under-another-parent = refused ((listedUnder "top").get "p" "gc") (
        listedElsewhere "'top'"
      );
      test-G8-siblings-refuses-a-child-listed-under-another-parent = refused ((listedUnder "top").get "a" "gs") (
        listedElsewhere "'top'"
      );
      test-G8-children-refuses-a-listed-child-with-no-parent = refused ((listedUnder null).get "p" "gc") (
        listedElsewhere "null"
      );
      test-G8-siblings-refuses-a-listed-child-with-no-parent = refused ((listedUnder null).get "a" "gs") (
        listedElsewhere "null"
      );
      # G11: an undeclared `marks` is refused at a host, a leaf and a root, by the evaluator's own text.
      test-G11-children-refuses-undeclared-marks-at-a-host = refused (noMarks.get "p" "gc") (
        undeclaredMarks "p"
      );
      test-G11-children-refuses-undeclared-marks-at-a-leaf = refused (noMarks.get "a" "gc") (
        undeclaredMarks "a"
      );
      test-G11-children-refuses-undeclared-marks-at-a-root = refused (noMarks.get "top" "gc") (
        undeclaredMarks "top"
      );
      test-G11-siblings-refuses-undeclared-marks-at-a-leaf = refused (noMarks.get "a" "gs") (
        undeclaredMarks "a"
      );
      test-G11-siblings-refuses-undeclared-marks-at-a-root = refused (noMarks.get "top" "gs") (
        undeclaredMarks "top"
      );
      test-A5-inheritAll-refuses-a-parent-cycle = refused (genScope.inheritAll { } v F.cycle "a") cycle;
      test-A5-ancestors-refuses-a-parent-cycle = refused (genScope.collectionAttr { } "ancestors" F.ex
        F.cycle
        "a"
      ) cycle;
      test-A5-neron-refuses-a-parent-cycle = refused (genScope.collectionAttr { } "neron" F.ex F.cycle
        "a"
      ) cycle;
      test-A6-inheritAll-refuses-the-retired-visited = refused (genScope.inheritAll {
        _visited = { };
      }) (refusals.unknownOption "gen-scope.inheritAll" [ "combine" ] "_visited");
      test-A6-inheritSet-refuses-the-retired-visited = refused (genScope.inheritSet {
        _visited = { };
      }) (refusals.unknownOption "gen-scope.inheritSet" [ "eq" ] "_visited");
      test-A7-followEdge-refuses-a-label-that-is-not-a-string = refused (genScope.followEdge 1 F.labelled
        "s"
      ) "gen-scope.followEdge: the label is a int, not a letter (a string)";

      # The one-hop reads refuse where `resolve` refuses.
      # E1: an evaluation declaring no `marks` is refused at the first read, at each of the five.
    }
    // builtins.listToAttrs (
      map
        (read: {
          name = "test-E1-${read}-refuses-an-undeclared-marks-floor";
          value =
            refused (F.five (F.hop { declareMarks = false; }) "s").${read}
              "gen-scope: node 's' is read for its boundary marks, but this evaluation declares no `marks` attribute — a scope that declares no boundary mark; `_: _: [ ]` states none. An absent mark is never read as an open floor (ADR-0026).";
        })
        [
          "imports"
          "label"
          "collectImports"
          "collectByLabel"
          "followEdge"
        ]
    )
    // {
      # E2, E3: a malformed edge list is refused by name.
      test-E2-followEdge-refuses-an-edge-attribute-that-is-not-a-list =
        refused (genScope.followEdge "include" (F.hop { edgesInclude.s = "r"; }) "s")
          ''gen-scope.resolve: node "s", letter 'include': the edge attribute is a string, not a list of node ids'';
      test-E3-followEdge-refuses-an-edge-target-that-is-not-an-id =
        refused (genScope.followEdge "include" (F.hop { edgesInclude.s = [ 7 ]; }) "s")
          ''gen-scope.resolve: node "s", letter 'include': an edge target is a int, not a node id (a string)'';
      # E4: the reserved letters `_` and `$` are WFL syntax and name no edge.
      test-E4-followEdge-refuses-the-reserved-letter-underscore =
        refused (genScope.followEdge "_" (F.hop { extra."edges-_" = _: _: [ "a" ]; }) "s")
          "gen-scope.wellFormed: alphabet carries the reserved letter '_' — `_` is the any-label wildcard of the path-expression grammar and `$` the extended label marking the end of a path (van Antwerpen 2018 Fig. 1); neither can also name an edge";
      test-E4-followEdge-refuses-the-reserved-letter-dollar =
        refused (genScope.followEdge "$" (F.hop { extra."edges-$" = _: _: [ "a" ]; }) "s")
          "gen-scope.wellFormed: alphabet carries the reserved letter '$' — `_` is the any-label wildcard of the path-expression grammar and `$` the extended label marking the end of a path (van Antwerpen 2018 Fig. 1); neither can also name an edge";
      # `subtypeOf` reads both records through `resolve`. A call in the retired form, two bare names
      # with no type rule, is refused rather than answered the other way round.
      test-subtypeOf-refuses-a-call-without-its-rules =
        refused
          (genScope.subtypeOf {
            eq =
              _: _: _:
              true;
          } records.self "point3" "point2")
          (
            refusals.missingField "gen-scope.subtypeOf" [
              "wf"
              "order"
              "typeSubtype"
            ] "wf"
          );
      test-subtypeOf-refuses-two-records-by-position =
        refused (genScope.subtypeOf records.options records.self "point3" "point2")
          (
            refusals.recordNotASet "gen-scope.subtypeOf" [
              "sub"
              "super"
            ] "point3"
          );
      test-subtypeOf-refuses-a-field-declared-twice = refused (records.subtype "diamond" "x") ''gen-scope.resolve: group "x" has more than one visible declaration, from ["left","right"]. That is an AMBIGUITY in the sense of Neron et al. 2015 (Fig. 3 rule (V); §2.2 Duplicate Declarations) — two declaration occurrences for one read. `single` answers with one declaration or REFUSES; read the group's `answers` to see every one'';
      test-subtypeOf-refuses-a-type-rule-that-does-not-answer = refused (records.subtype "word" "x") "gen-scope.subtypeOf: `typeSubtype` answered a string for field 'x'; it answers a boolean, or the list of `{ sub; super; }` record pairs that must hold";
    };
}
