{
  genScope,
  genPreludeLib,
  ...
}:
let
  H = import ./_helpers.nix { inherit genScope genPreludeLib; };
  inherit (H)
    mkKind
    mkKinds
    exactly
    ;

  # ── THE CONSTRUCTOR'S RESERVED-LABEL COLLISION ──
  # Both privileged relations are supplied EXPLICITLY, so the label the caller offers has something
  # to collide with. `collide` varies only that label; `ci/tests/build-nodes.nix` runs the same
  # fixture for the boolean half and for the ordinary-label controls.
  collide =
    labels:
    genScope.mkRoots {
      parentGraph = genScope.graph.edge {
        from = "a";
        to = "root";
      };
      importGraph = genScope.graph.edge {
        from = "a";
        to = "lib1";
      };
      edgeGraphs = map (label: {
        inherit label;
        graph = genScope.graph.edge {
          from = "a";
          to = "HIJACKED";
        };
      }) labels;
    };
  # The invariant frame of that refusal, with the two parts a cell varies left to the cell — the
  # rendered label list and the per-label explanation, which are what a caller reads to learn WHICH
  # of the two names they hit and WHICH argument owns it.
  reservedLabelRefusal =
    rendered: explained:
    "gen-scope.mkRoots: `edgeGraphs` carries reserved label(s) ${rendered}: ${explained}. A reserved label is this library's own name for a relation it privileges, and `edgeGraphs` does not extend to it — supply those edges as the argument named, or relabel them.";
  containment = "'P' is the containment relation, whose edges arrive as the `parentGraph` argument";
  importing = "'I' is the import relation, whose edges arrive as the `importGraph` argument";
in
{
  config.flake.testsError.build-nodes-reserved-labels = {
    test-a-reserved-P-names-the-label-and-the-argument-that-owns-it = {
      expr = (collide [ "P" ]).nodes.a.parent;
      expectedError = {
        type = "ThrownError";
        msg = exactly (reservedLabelRefusal ''["P"]'' containment);
      };
    };
    test-a-reserved-I-names-the-label-and-the-argument-that-owns-it = {
      expr = (collide [ "I" ]).nodes.a.decls.__edges.I;
      expectedError = {
        type = "ThrownError";
        msg = exactly (reservedLabelRefusal ''["I"]'' importing);
      };
    };
    # A caller who offered both is told about both. A refusal naming only the first would send them
    # back for a second round over a defect they made once.
    test-both-reserved-labels-are-named-in-one-refusal = {
      expr =
        (collide [
          "P"
          "I"
        ]).a.parent;
      expectedError = {
        type = "ThrownError";
        msg = exactly (reservedLabelRefusal ''["P","I"]'' "${containment}; ${importing}");
      };
    };
    # The calculus's non-letters: a label no alphabet may list is refused at the lift, not carried
    # to be walked by nothing.
    test-a-reserved-underscore-names-the-label-and-why-no-letter-walks-it = {
      expr = (collide [ "_" ]).nodes.a.decls.__edges;
      expectedError = {
        type = "ThrownError";
        msg = exactly (
          reservedLabelRefusal ''["_"]'' "'_' is the path-expression grammar's any-label wildcard, which no alphabet may list as a letter"
        );
      };
    };
    test-a-reserved-dollar-names-the-label-and-why-no-letter-walks-it = {
      expr = (collide [ "$" ]).nodes.a.decls.__edges;
      expectedError = {
        type = "ThrownError";
        msg = exactly (
          reservedLabelRefusal ''["$"]'' "'$' is the extended label marking the end of a path, which no alphabet may list as a letter"
        );
      };
    };
  };

  # ── MULTI-PARENT ATTACHMENT, THE DOORS ──
  # `ci/tests/build-nodes.nix` asserts THAT `mintAttachmentId`/`parseParent` refuse each of their
  # three decidable failure modes (O5/O6/O7 in the carrying spec); WHICH one fired is a claim about
  # the message, asserted here.
  config.flake.testsError.multi-parent-attachment-refusals = {
    # O5 — bareId already contains '@'.
    test-mintAttachmentId-refuses-a-bareId-containing-at = {
      expr = genScope.mintAttachmentId "heddle@shaft1" [ "shaft1" "shaft2" ] "shaft1";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: mintAttachmentId: bareId 'heddle@shaft1' contains '@', reserved to separate a multiply-attached id from its parent (Neron §2.2, mkRoots' own throw). Choose a bareId with no '@'.";
      };
    };

    # O6 — parent is not a member of parents.
    test-mintAttachmentId-refuses-a-parent-not-in-parents = {
      expr = genScope.mintAttachmentId "heddle" [ "shaft1" "shaft2" ] "shaft3";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: mintAttachmentId: parent 'shaft3' is not a member of the parents passed for 'heddle'.";
      };
    };

    # O7 — non-string/non-list arguments, each named with its actual (wrong) type.
    test-mintAttachmentId-refuses-a-non-string-bareId = {
      expr = genScope.mintAttachmentId 1 [ "shaft1" "shaft2" ] "shaft1";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: mintAttachmentId: bareId must be a string, got int";
      };
    };
    test-mintAttachmentId-refuses-a-non-list-parents = {
      expr = genScope.mintAttachmentId "heddle" "shaft1" "shaft1";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: mintAttachmentId: parents must be a list, got string";
      };
    };
    test-mintAttachmentId-refuses-a-non-string-parent = {
      expr = genScope.mintAttachmentId "heddle" [ "shaft1" "shaft2" ] 3;
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: mintAttachmentId: parent must be a string, got int";
      };
    };
    test-parseParent-refuses-a-non-string-id = {
      expr = genScope.parseParent [ ];
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope: parseParent: id must be a string, got list";
      };
    };
  };

  # ── THE CONSTRUCTOR'S RESERVED LABELS ──
  # `mkRoots` refuses a caller's `edgeGraphs` label that is one of its own two. `tryEval` can say
  # THAT it refused, and `tests/build-nodes.nix` does; WHICH label was offered and WHICH argument
  # already owns it is a claim about the text, and a caller told only that "a label is reserved" is
  # sent to read the constructor for the pair — which is the reading the reservation exists to spare
  # them. Two labels means two repairs (`parentGraph` or `importGraph`), so each is pinned on its own
  # rather than through one cell standing for both.
  # ── THE VERTEX-ORDER REFUSALS ──
  # `expr` here is a message, not a boolean, which is the whole reason these live in this output.
  # The scope refusal is keyed on the FAILED CONJUNCT, so each limb gets its own cell: a roster of
  # example shapes would leave gaps, and the count is whatever the predicate has.
  config.flake.testsError.vertex-order-refusals =
    let
      pg = genScope.graph.edge {
        from = "a";
        to = "root";
      };
      built = genScope.mkRoots { parentGraph = pg; };
      attrs = {
        children = _self: _id: { };
        imports = _self: _id: [ ];
      };
      scopeRefusal =
        entry: detail:
        exactly (
          "gen-scope.${entry}: `scope` must be the record returned by `mkRoots` ({ nodes, nodeOrder }); "
          + detail
          + ". A node map alone does not carry the declared order — pass the whole record."
        );
    in
    {
      # O6 — a label names a DIMENSION. The list form makes a second claim on one label expressible
      # where the attrset could not, so the list form owes the refusal.
      test-O6-a-duplicate-label-is-refused-by-name = {
        expr =
          (genScope.mkRoots {
            parentGraph = pg;
            edgeGraphs = [
              {
                label = "M";
                graph = genScope.graph.edge {
                  from = "n";
                  to = "m";
                };
              }
              {
                label = "M";
                graph = genScope.graph.edge {
                  from = "d";
                  to = "c";
                };
              }
            ];
          }).nodeOrder;
        expectedError = {
          type = "ThrownError";
          msg = exactly ''gen-scope.mkRoots: `edgeGraphs` claims label(s) ["M"] more than once. A label names a dimension, not a node, so two contributions under one label is a collision with no order semantics to resolve it — merge them with `overlay` before contributing, or give each its own label.'';
        };
      };

      # O14, limb 1 — a bare NODE MAP where the record belongs. This is the shape that used to be
      # served silently on every enumerating read.
      test-O14-a-node-map-is-refused-with-the-conjunct-named = {
        expr = (genScope.eval { } attrs built.nodes).allNodeIds;
        expectedError = {
          type = "ThrownError";
          msg = scopeRefusal "eval" "received an attrset with no `nodes`";
        };
      };

      # O14, limb 2 — the ADVERSARIAL graph, whose node ids are literally `nodes` and `nodeOrder`.
      # Its key set is IDENTICAL to the record's, so only the TYPE discriminates.
      test-O14-the-adversarial-node-map-is-refused-on-type = {
        expr =
          (genScope.eval { } attrs (
            (genScope.mkRoots {
              parentGraph = genScope.graph.overlays [
                (genScope.graph.node "nodes")
                (genScope.graph.node "nodeOrder")
              ];
            }).nodes
          )).allNodeIds;
        expectedError = {
          type = "ThrownError";
          msg = scopeRefusal "eval" "received an attrset whose `nodeOrder` is a set, not a list";
        };
      };

      # O14, limb 3 — not an attrset at all.
      test-O14-a-non-attrset-is-refused-with-its-type-named = {
        expr = (genScope.eval { } attrs [ ]).allNodeIds;
        expectedError = {
          type = "ThrownError";
          msg = scopeRefusal "eval" "received a list";
        };
      };

      # O14 — the refusal is the ENTRY's, so the message names the entry the caller wrote.
      test-O14-the-message-names-the-entry-that-was-called = {
        expr = (genScope.evalDebug { } attrs built.nodes).node "a";
        expectedError = {
          type = "ThrownError";
          msg = scopeRefusal "evalDebug" "received an attrset with no `nodes`";
        };
      };
    };

  # ── THE SELECTION CHANNEL'S REFUSAL, AND THE DESCENT NAMING BESIDE IT ──
  # `ci/tests/child-selection.nix` asserts THAT a minting body is refused, and a boolean cannot say
  # WHICH of the two things a caller must now do — register the node, or declare a spawn. That is a
  # claim about the text, so it lives here.
  #
  # The two cells are one subject entered from its two ends. A caller who wrote a growth body on
  # the wrong channel meets the first; a caller who moved it to the right channel and then declared
  # it as an expansion into its OWN kind meets the second. The second used to answer with a CYCLE
  # message — true, since a self-loop is a 1-cycle in `below`, and about a relation the author was
  # not thinking of as a graph. Both messages now name the concept that was violated.
  config.flake.testsError.child-selection-refusals =
    let
      selectionScope = {
        nodes = {
          host = {
            id = "host";
            kind = "t";
            parent = null;
            decls = { };
          };
          kid = {
            id = "kid";
            kind = "t";
            parent = "host";
            decls = { };
          };
        };
        nodeOrder = [
          "host"
          "kid"
        ];
      };
    in
    {
      # TWO offending keys and one registered one in the same body: the message enumerates every
      # key it refuses rather than stopping at the first, and the registered sibling is absent from
      # that list, so the cell reads the PREDICATE and not merely the throw.
      test-a-minted-child-names-the-host-the-keys-and-the-ground = {
        expr = genScope.childrenIds (genScope.eval { } {
          children =
            _self: id:
            if id == "host" then
              {
                alpha = {
                  id = "alpha";
                  kind = "t";
                  parent = "host";
                  decls = { };
                };
                zeta = {
                  id = "zeta";
                  kind = "t";
                  parent = "host";
                  decls = { };
                };
                inherit (selectionScope.nodes) kid;
              }
            else
              { };
        } selectionScope) "host";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: node 'host' declares child(ren) [\"alpha\",\"zeta\"] that the scope does not carry. `children` SELECTS among the nodes the scope already registered — it is not a growth channel, and a record under an unregistered key is a node minted while the attribute is read, whose kind nothing can have checked descends its host's. Growth is the spawn channel's: declare it on the host's kind as `mkKind { spawns.<label> = { produced = \"<kind>\"; builder = self: id: …; }; }` with the produced kind named in that kind's `below`. To keep a node here, register it in the scope and select it.";
        };
      };

      # A kind that spawns its own kind. `mkKind` accepts `spawns.a` when `below` carries `a` —
      # `elem "a" [ "a" ]` holds — and what it builds is a declaration. The fold cannot mint it: `a`
      # is not minted before itself, so the refusal is the unresolved-name one (G1).
      test-G1-a-self-spawning-declaration-cannot-be-minted = {
        expr = builtins.seq (mkKinds [
          (mkKind {
            below = [ "a" ];
            spawns.a.produced = "a";
            spawns.a.builder = _self: _id: { };
          } "a")
        ]) null;
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.mkKinds: kind 'a' names 'a' in `below`, which no kind registered before it carries. A kind resolves its `below` names against the kinds declared EARLIER in the list, so declare every kind after the kinds its `below` names; a kind naming itself, or a cycle of kinds, has no such order and cannot be declared.";
        };
      };
      # G2: a two-cycle misses at its first member, in the caller's list order.
      test-G2-a-two-cycle-misses-at-its-first-member = {
        expr = builtins.seq (mkKinds [
          (mkKind {
            below = [ "b" ];
          } "a")
          (mkKind {
            below = [ "a" ];
          } "b")
        ]) null;
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.mkKinds: kind 'a' names 'b' in `below`, which no kind registered before it carries. A kind resolves its `below` names against the kinds declared EARLIER in the list, so declare every kind after the kinds its `below` names; a kind naming itself, or a cycle of kinds, has no such order and cannot be declared.";
        };
      };
      # The attribute-set form is retired by name, pointing at the list form.
      test-the-attribute-set-form-is-refused-by-name = {
        expr = builtins.seq (mkKinds { a = mkKind { } "a"; }) null;
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope.mkKinds: expected a LIST of kind declarations, not an attribute set. Kinds are minted in list order, each against the kinds declared before it, and an attribute set has no order to mint in: list the declarations with every kind after the kinds its `below` names.";
        };
      };
    };

  # ── A CHILD CHANNEL'S VALUE, REFUSED BY NAME ──
  # A builder or a `children` body answers a list of `{ name; value; }` or an attribute set
  # (`lib/eval.nix`, `childSetOf`). A list naming one child twice, a list entry that is not a pair,
  # and a value of neither shape each reached Nix as the anonymous, uncatchable `expected a set but
  # found a list`; each is refused here naming the channel that received it. The clean arms are
  # `tests/child-order.nix`.
  config.flake.testsError.child-order-refusals =
    let
      hostWith =
        builder:
        mkKinds [
          (mkKind { } "member")
          (mkKind {
            below = [ "member" ];
            spawns.member.produced = "member";
            spawns.member.builder = builder;
          } "host")
        ];
      scopeOf =
        kinds:
        genScope.mkRoots {
          inherit kinds;
          parentGraph = genScope.graph.edge {
            from = "s:a";
            to = "h";
          };
          importGraph = genScope.graph.empty;
          decls = {
            h = { };
            "s:a" = { };
          };
          kindById = {
            h = "host";
            "s:a" = "member";
          };
        };
      parseParent = id: if id == "h" || id == "s:a" then null else "h";
      evOf =
        children: builder:
        genScope.eval { inherit parseParent; } {
          imports = _: _: [ ];
          inherit children;
        } (scopeOf (hostWith builder));
      none = _: _: { };
      spawning = evOf none;
      pair = name: {
        inherit name;
        value = { };
      };
    in
    {
      test-a-list-builder-writing-a-child-twice-is-refused-by-name = {
        expr = genScope.childrenIds (spawning (
          _: id:
          if id == "h" then
            [
              (pair "u:x")
              (pair "u:y")
              (pair "u:x")
            ]
          else
            [ ]
        )) "h";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: kind 'host' spawn 'member' returned the child 'u:x' twice. A child's key is its identity, so two entries under one key are two records for one node. Return each child once.";
        };
      };
      test-a-list-selection-naming-a-child-twice-is-refused-by-name = {
        expr = genScope.childrenIds (evOf (
          _: id:
          if id == "h" then
            [
              (pair "s:a")
              (pair "s:a")
            ]
          else
            [ ]
        ) none) "h";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: the `children` body of node 'h' returned the child 's:a' twice. A child's key is its identity, so two entries under one key are two records for one node. Return each child once.";
        };
      };
      test-a-list-entry-that-is-not-a-pair-is-refused-by-position = {
        expr = genScope.childrenIds (spawning (
          _: id:
          if id == "h" then
            [
              (pair "u:a")
              { name = "u:b"; }
            ]
          else
            [ ]
        )) "h";
        expectedError = {
          type = "ThrownError";
          msg = exactly ''gen-scope: kind 'host' spawn 'member' returned a list whose entry 1 is an attribute set with the fields ["name"]. A list of children is a list of `{ name = <child id>; value = <record>; }` pairs, in production order; write each child as one.'';
        };
      };
      test-a-value-of-neither-shape-is-refused-by-its-type = {
        expr = genScope.childrenIds (spawning (_: _: "u:a")) "h";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-scope: kind 'host' spawn 'member' returned a string. A child channel answers a list of `{ name = <child id>; value = <record>; }` pairs, whose order is the list's, or an attribute set keyed by child id, whose order is its names'.";
        };
      };
    };
}
