# THE DOOR TABLE (`prelude.door`, R7 argument structure / R5 field closure) —
# every published step of gen-scope that takes a RECORD, read by `ci/tests/door-checks.nix`
# (catchability, contracts, the guard, G3) and `ci/tests-error.nix`'s `door-checks` (the refusal
# bytes). It lives outside ./tests so the harness does not collect it as a test module.
#
# After P2 a door is one of two steps (R7). An OPTIONS step is a closed set, first in the call: a
# row is the door and its `optional` names. A RECORD step is an open data record (R5): a row is the
# step as applied (every earlier operand already supplied), its `required` fields, its `optional`
# ones where it publishes any (`argumentBinding`'s `definer`), a `good` record,
# the field `drop` removes for the missing-field cell, and — for a record behind an options step —
# `guardedBy`, the options row whose names the record refuses (`optionsStep`, G10). `step good` must
# answer: that is each row's live control, so a refusal below is the check firing and not a broken
# fixture.
#
# The positional entries (`solve`, `wellFoundedModel`, `leastModel`, `leastModelUnary`,
# `leastModelRounds`, `mkProgram`, `mintStrata`, `foldContributions`, `whyModel`) carry no row: their arity is
# structural and they have no field check.
{ genScope, genGraph }:
let
  S = genScope;

  # a imports b, b imports c; a's parent is root. The resolution doors' options are read over it.
  roots = S.mkRoots {
    parentGraph = S.graph.edge {
      from = "a";
      to = "root";
    };
    importGraph = S.graph.overlays [
      (S.graph.edge {
        from = "a";
        to = "b";
      })
      (S.graph.edge {
        from = "b";
        to = "c";
      })
    ];
    decls = {
      root.val = "from-root";
      a = { };
      b.val = "from-b";
      c = {
        val = "from-c";
        extra = "c-extra";
      };
    };
    kindById = { };
  };
  attributes = {
    children = _: id: if id == "root" then { inherit (roots.nodes) a; } else { };
    imports = self: id: (self.node id).decls.__edges.I or [ ];
    # The boundary-mark floor the calculus reads (`resolve`'s G3 row); `[ ]` states none.
    marks = _: _: [ ];
  };
  ev = S.eval { } attributes roots;

  # The cold fold's operands, over a one-node scope and the empty declared relation.
  foldScope = S.mkRoots {
    parentGraph = S.graph.node "n";
    decls.n.v = 1;
    kindById.n = "host";
    kinds = S.mkKinds [ (S.mkKind { } "host") ];
  };
  foldRecord = {
    scope = foldScope;
    parseParent = _: null;
    schedule.equations.v = {
      name = "v";
      kind = "synthesized";
      readsAttrs = [ ];
      stratum = "resolution";
      compute = self: id: (self.node id).decls.v;
    };
    declaredDependencies = import ./tests/_fixtures/declared.nix {
      inherit genGraph;
      scope = foldScope;
    } { };
  };

  warmRecord = {
    scope = roots;
    inherit attributes;
    prior = null;
    decision = S.coldDecision;
  };
in
{
  inherit
    ev
    roots
    attributes
    foldRecord
    warmRecord
    ;

  options = {
    mkRoots.optional = [
      "containedAs"
      "decls"
      "edgeGraphs"
      "importGraph"
      "kindById"
      "kinds"
      "parentGraph"
      "strict"
    ];
    circular.optional = [ "carrier" ];
    collect.optional = [ "filter" ];
    collectionAttr.optional = [
      "combine"
      "filter"
    ];
    eval.optional = [
      "decision"
      "declaredDependencies"
      "parseParent"
      "prior"
      "provenance"
    ];
    evalDebug.optional = [ "parseParent" ];
    evalWarm.optional = [
      "declaredDependencies"
      "parseParent"
      "provenance"
    ];
    foldEquations.optional = [
      "decision"
      "prior"
      "settings"
    ];
    "inherit'".optional = [ ];
    inheritAll.optional = [ "combine" ];
    inheritSet.optional = [ "eq" ];
    mkKind.optional = [
      "below"
      "dedupKey"
      "foldFragments"
      "kindValue"
      "nta"
      "ntaOnDemand"
      "resolve"
      "spawns"
    ];
    mkRule.optional = [
      "neg"
      "pos"
    ];
    resolveClaims.optional = [ "ctx" ];
    subtypeOf.optional = [ "eq" ];
  };

  # The options doors whose next step is not a record: positional operands (or nothing) follow.
  notChained = [
    "mkRoots"
    "circular"
    "collect"
    "collectionAttr"
    "eval"
    "evalDebug"
    "inherit'"
    "inheritAll"
    "inheritSet"
    "mkKind"
    "mkRule"
    "resolveClaims"
    "subtypeOf"
  ];

  records = {
    acceptanceSignal = {
      step = S.acceptanceSignal;
      required = [
        "baseline"
        "reading"
      ];
      good = {
        baseline = null;
        reading = null;
      };
      drop = "reading";
    };
    argumentBinding = {
      step = S.argumentBinding;
      required = [
        "scope"
        "name"
        "supplyRoute"
      ];
      optional = [ "definer" ];
      good = {
        scope = "root";
        name = "pkgs";
        supplyRoute = "specialArgs";
      };
      drop = "supplyRoute";
    };
    ascend = {
      step = S.ascend;
      required = [
        "advance"
        "bottomOf"
        "bound"
        "members"
        "settledBy"
      ];
      good = {
        members = [ ];
        bottomOf = _: 0;
        advance = v: v;
        settledBy =
          _: _: _:
          true;
        bound = [ ];
      };
      drop = "bound";
    };
    "graph.connect" = {
      step = S.graph.connect;
      required = [
        "from"
        "to"
      ];
      good = {
        from = S.graph.node "a";
        to = S.graph.node "b";
      };
      drop = "to";
    };
    decisionFindings = {
      step = S.decisionFindings;
      required = [
        "decision"
        "nodeIds"
        "resolutional"
      ];
      good = {
        decision = S.coldDecision;
        nodeIds = [ ];
        resolutional = _: [ ];
      };
      drop = "nodeIds";
    };
    "graph.edge" = {
      step = S.graph.edge;
      required = [
        "from"
        "to"
      ];
      good = {
        from = "a";
        to = "b";
      };
      drop = "from";
    };
    evalWarm = {
      step = S.evalWarm { };
      required = [
        "attributes"
        "decision"
        "prior"
        "scope"
      ];
      good = warmRecord;
      drop = "decision";
      guardedBy = "evalWarm";
    };
    foldEquations = {
      step = S.foldEquations { };
      required = [
        "declaredDependencies"
        "parseParent"
        "schedule"
        "scope"
      ];
      good = foldRecord;
      drop = "schedule";
      guardedBy = "foldEquations";
    };
    mintNtaId = {
      step = S.mintNtaId;
      required = [
        "host"
        "name"
        "group"
        "key"
      ];
      good = {
        host = "h";
        name = "n";
        group = "g";
        key = "k";
      };
      drop = "group";
    };
    mkDecision = {
      step = S.mkDecision;
      required = [
        "isClean"
        "reusable"
      ];
      good = S.coldDecision;
      drop = "reusable";
    };
    mkFacade = {
      step = S.mkFacade;
      required = [
        "get"
        "nodeIds"
        "resolutional"
      ];
      good = {
        get = null;
        nodeIds = null;
        resolutional = null;
      };
      drop = "get";
    };
    seamAcquisitionDefect = {
      step = S.seamAcquisitionDefect;
      required = [
        "declared"
        "reader"
        "target"
      ];
      optional = [
        "attrName"
        "through"
      ];
      good = {
        reader = "a";
        target = "a";
        declared = [ ];
      };
      drop = "target";
    };
    shadow = {
      step = S.shadow;
      required = [
        "inner"
        "outer"
      ];
      good = {
        inner = { };
        outer = { };
      };
      drop = "outer";
    };
    stratify = {
      step = S.stratify;
      required = [
        "advance"
        "describe"
        "schedule"
        "seed"
        "stratumOf"
        "within"
      ];
      good = {
        schedule = [ ];
        stratumOf = _: 0;
        within = _: _: true;
        seed = [ ];
        advance = _: {
          emitted = [ ];
          settled = [ ];
        };
        describe = _: "";
      };
      drop = "seed";
    };
  };
}
