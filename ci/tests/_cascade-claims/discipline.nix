{
  genScope,
  lib,
  ...
}:
let
  F = import ./_fixtures.nix { inherit genScope lib; };
  inherit (F)
    mkKind
    mkKinds
    mkClaim
    resolveClaims
    didThrow
    survivesWhnf
    subjA
    ;

  # ── (a) THE DISCIPLINE FIXTURE ──
  ctxIn = {
    alpha = 1;
    beta = {
      nested = true;
    };
  };
  probe = c: ctx: {
    ctxNames = builtins.attrNames ctx;
    ctxAlpha = ctx.alpha;
    ctxHasResources = ctx ? resources;
    ctxHasWiring = ctx ? wiring;
    ctxHasTrace = ctx ? trace;
    claimNames = builtins.attrNames c;
    # ARMED: the same reading with one field added. The exact-set cell above must reject it, or
    # the equality is satisfied by any superset and the row it discharges is untested.
    claimNamesPlusOne = builtins.attrNames (c // { _extra = true; });
    claimCarriesBookkeeping = c ? _reserved;
  };
  disciplineKinds = mkKinds [
    (mkKind {
      resolve = c: ctx: { resources.leafSeen = probe c ctx; };
    } "leaf")
    (mkKind {
      below = [ "leaf" ];
      resolve = c: ctx: {
        resources.compSeen = probe c ctx;
        claims = [
          (mkClaim {
            kind = "leaf";
            subject = c.subject;
          })
        ];
      };
    } "comp")
  ];
  disciplineRun =
    resolveClaims
      {
        ctx = ctxIn;
      }
      disciplineKinds
      [
        (mkClaim {
          kind = "comp";
          subject = subjA;
          extra = "payload";
        })
      ];
  comp = disciplineRun.resources.comp.compSeen;
  leaf = disciplineRun.resources.leaf.leafSeen;
  # ── (b) THE ARMED CONSTRUCTOR VARIANT ──
  # The constructor with its kind check in a FIELD rather than in the chain's condition. Refuses
  # the same inputs; refuses them somewhere else.
  lazilyCanonicalizing =
    args:
    let
      canon =
        k:
        if builtins.isAttrs k && (k._type or null) == "gen-scope/kind" then
          k.name
        else if builtins.isString k then
          k
        else
          throw "armed variant: `kind` is neither a kind value nor a kind-name string";
    in
    if !(args ? kind) then
      throw "armed variant: missing required field `kind`"
    else if !(args ? subject) then
      throw "armed variant: missing required field `subject`"
    else
      builtins.removeAttrs args [
        "kind"
        "subject"
      ]
      // {
        _type = "gen-scope/claim";
        kind = canon args.kind;
        inherit (args) subject;
        _reserved = [ ];
      };
  leafKindValue = mkKind {
    resolve = _: _: { };
  } "leaf";
in
{
  flake.tests.cascade-claims = {
    # ── (a) EMISSION ⊥ CONSUMPTION, BY SIGNATURE ──
    # A resolver sees the claim's own fields plus `_path`, and the caller's context verbatim —
    # never resources, wiring, trace, or any partial view of the run.
    test-comp-ctx-names-verbatim = {
      expr = comp.ctxNames;
      expected = [
        "alpha"
        "beta"
      ];
    };
    test-comp-ctx-value-verbatim = {
      expr = comp.ctxAlpha;
      expected = 1;
    };
    test-comp-ctx-no-resources = {
      expr = comp.ctxHasResources;
      expected = false;
    };
    test-comp-ctx-no-wiring = {
      expr = comp.ctxHasWiring;
      expected = false;
    };
    test-comp-ctx-no-trace = {
      expr = comp.ctxHasTrace;
      expected = false;
    };
    test-comp-claim-names = {
      expr = comp.claimNames;
      expected = [
        "_path"
        "_type"
        "extra"
        "kind"
        "subject"
      ];
    };
    test-leaf-ctx-names-verbatim = {
      expr = leaf.ctxNames;
      expected = [
        "alpha"
        "beta"
      ];
    };
    test-leaf-ctx-no-resolution-view = {
      expr = [
        leaf.ctxHasResources
        leaf.ctxHasWiring
        leaf.ctxHasTrace
      ];
      expected = [
        false
        false
        false
      ];
    };
    test-leaf-claim-names = {
      expr = leaf.claimNames;
      expected = [
        "_path"
        "_type"
        "kind"
        "subject"
      ];
    };

    # ── (c) THE RESOLVER'S VIEW IS THE DOCUMENTED SET, EXACTLY ──
    # The two cells above assert the set; these two arm that assertion and pin what the view does
    # NOT carry. An equality against a list is only a statement about a superset until something
    # shows a superset failing it.
    test-armed-one-extra-field-fails-the-exact-set = {
      expr = comp.claimNamesPlusOne == comp.claimNames;
      expected = false;
    };
    test-resolver-view-strips-the-bookkeeping-channel = {
      expr = [
        comp.claimCarriesBookkeeping
        leaf.claimCarriesBookkeeping
      ];
      expected = [
        false
        false
      ];
    };

    # ── (b) THE KIND IS CANONICALIZED WHERE THE CLAIM IS WRITTEN ──
    # A record is in weak head normal form before any field is looked at, so a check bound to a
    # field is a check that fires wherever something eventually forces it. These cells discriminate
    # the two by forcing to weak head normal form and no further.
    test-non-kind-refused-at-weak-head-normal-form = {
      expr = survivesWhnf (mkClaim {
        kind = 42;
        subject = subjA;
      });
      expected = false;
    };
    test-armed-lazy-canonicalization-survives-weak-head-normal-form = {
      expr = survivesWhnf (lazilyCanonicalizing {
        kind = 42;
        subject = subjA;
      });
      expected = true;
    };
    # The armed variant refuses the same input, only later — so the cell above is about WHERE the
    # refusal fires and not about one construction refusing something the other accepts.
    test-armed-lazy-canonicalization-refuses-under-deep-forcing = {
      expr = didThrow (lazilyCanonicalizing {
        kind = 42;
        subject = subjA;
      });
      expected = true;
    };
    test-control-a-well-formed-claim-survives-weak-head-normal-form = {
      expr = survivesWhnf (mkClaim {
        kind = "leaf";
        subject = subjA;
      });
      expected = true;
    };
    test-missing-kind-refused-at-weak-head-normal-form = {
      expr = survivesWhnf (mkClaim {
        subject = subjA;
      });
      expected = false;
    };
    test-missing-subject-refused-at-weak-head-normal-form = {
      expr = survivesWhnf (mkClaim {
        kind = "leaf";
      });
      expected = false;
    };
    test-kind-value-canonicalizes-to-its-name = {
      expr =
        (mkClaim {
          kind = leafKindValue;
          subject = subjA;
        }).kind;
      expected = "leaf";
    };
    test-kind-name-string-passes-through = {
      expr =
        (mkClaim {
          kind = "leaf";
          subject = subjA;
        }).kind;
      expected = "leaf";
    };
    # A kind record whose own name is not a string denotes no attribute, and the name is what
    # every later read indexes by.
    test-kind-value-with-a-non-string-name-refused = {
      expr = survivesWhnf (mkClaim {
        kind = {
          _type = "gen-scope/kind";
          name = 42;
        };
        subject = subjA;
      });
      expected = false;
    };

    # ── A SHADOWING PAYLOAD IS REFUSED WHERE IT IS WRITTEN ──
    # On the same terms as the three arms beside it, none of which holds a path either.
    test-payload-shadowing-an-engine-field-refused-at-weak-head-normal-form = {
      expr = survivesWhnf (mkClaim {
        kind = "leaf";
        subject = subjA;
        _path = [ 9 ];
      });
      expected = false;
    };
    test-payload-shadowing-the-bookkeeping-channel-refused = {
      expr = survivesWhnf (mkClaim {
        kind = "leaf";
        subject = subjA;
        _reserved = [ "x" ];
      });
      expected = false;
    };
    test-control-an-ordinary-payload-key-is-carried = {
      expr =
        (mkClaim {
          kind = "leaf";
          subject = subjA;
          extra = "payload";
        }).extra;
      expected = "payload";
    };
    test-a-built-claim-declares-no-violation = {
      expr =
        (mkClaim {
          kind = "leaf";
          subject = subjA;
        })._reserved;
      expected = [ ];
    };
  };
}
