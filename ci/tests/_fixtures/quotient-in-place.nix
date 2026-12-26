# THE QUOTIENT TEST READ IN PLACE — the spelling, its sites, and one planted evaluator per site.
#
# `lib/eval.nix` reads the quotient test at each site that needs it rather than binding a
# per-evaluation set, so an evaluation allocates nothing for it. The price is one predicate written at
# every site, and two copies of one predicate agree only while someone keeps them in step. This
# fixture is what keeps them in step: it finds every copy by its ONE spelling, and plants a misspelt
# copy at each site in turn, so the suites can say which behaviour each site carries.
#
#   the spelling   (runAttributes.${a}.kind or null) == "circular"
#                    && (runAttributes.${a}.carrier.quotient or null) == true
#
# The plant misspells `quotient` at one site only, which is the drift the guard exists for: a
# misspelt read answers `null`, so the site reads `false` and nothing throws.
#
# NOT A SUITE: under `_fixtures/`, which the tree importer skips. Read by `tests/quotient-in-place.nix`
# (the pin, the `tryEval` behaviours, and the readers of the `nta` channel alone, which carry no
# copy) and `tests-error/quotient-in-place.nix` (the sites whose
# behaviour is a message).
{
  genScope,
  genGraph,
  genPreludeLib,
  genAlgebra,
}:
let
  prelude = genPreludeLib;
  source = builtins.readFile ../../../lib/eval.nix;

  # Groups: 1 the text up to `carrier.`, 2 the name the `kind` read selects, 3 the name the
  # `carrier` read selects, 4 the text after `quotient`. Whitespace between the conjuncts is free,
  # so the formatter's line breaks are not a second spelling.
  spelling = "(\\(runAttributes\\.[$][{]([A-Za-z]+)[}]\\.kind or null\\) == \"circular\"[[:space:]]+&& \\(runAttributes\\.[$][{]([A-Za-z]+)[}]\\.carrier\\.)quotient( or null\\) == true)";
  parts = builtins.split spelling source;
  matches = builtins.filter builtins.isList parts;

  # Every read of a declaration's carrier through `runAttributes`, whatever follows it.
  carrierReads = builtins.length (
    builtins.filter builtins.isList (
      builtins.split "runAttributes\\.[$][{][A-Za-z]+[}]\\.carrier" source
    )
  );

  # The source with site `k`'s `quotient` misspelt, every other site as written.
  plantedText =
    k:
    let
      go =
        i: j: acc:
        if i == builtins.length parts then
          acc
        else
          let
            p = builtins.elemAt parts i;
          in
          if builtins.isString p then
            go (i + 1) j (acc + p)
          else
            go (i + 1) (j + 1) (
              acc
              + builtins.elemAt p 0
              + (if j == k then "quotientMisspelt" else "quotient")
              + builtins.elemAt p 3
            );
      text = go 0 0 "";
    in
    # the round trip writes the source back byte for byte everywhere but the one site
    assert k < 0 -> text == source;
    assert k >= 0 -> text != source;
    builtins.replaceStrings [ "import ./" ] [ "import ${../../../lib}/" ] text;

  cascade = import ../../../lib/cascade.nix {
    inherit prelude;
    algebra = genAlgebra;
  };
  instantiate =
    text:
    import (builtins.toFile "eval-quotient-plant.nix" text) {
      inherit prelude;
      graph = genGraph;
      inherit
        (import ../../../lib/require-scope.nix {
          inherit prelude;
          inherit (cascade) kindSetDefect sameKindValue;
        })
        requireScope
        ;
      inherit (import ../../../lib/require-declared-dependencies.nix { graph = genGraph; })
        requireDeclaredDependencies
        ;
    };

  # ── the witnesses, over one evaluator ──
  fx = import ./nta.nix { inherit genScope; };
  inherit (genScope) circular mkKind mkKinds;
  q =
    circular
      {
        carrier = {
          bottom = 0;
          leq = a: b: a <= b;
          height = 1;
          quotient = true;
        };
      }
      (
        _: _: _:
        0
      );
  extra = {
    inherit q;
    # an `nta` child reading its own quotient attribute through its own reader
    own = self: id: self.get id "q";
    readOwn = self: _: self.getNta "sub" "g" "b" "own";
    # the root reading its child's quotient attribute through `getNta`
    readQ = self: _: self.getNta "sub" "g" "b" "q";
  };
  addr = def: at: {
    attr = "defs";
    inherit def at;
  };
  # A candidate group (`mkCandidates`): the evaluator's other branch for an `nta` child's record.
  candidates = mkKind {
    nta.x =
      _: id:
      if id == "r" then { g = genScope.mkCandidates { members.k = [ (addr 0 [ "s" ]) ]; }; } else { };
  } "candidates";
  candidatesRun =
    evaluator:
    evaluator { } (
      fx.attributes
      // extra
      // {
        readOwn = self: _: self.getNta "x" "g" "k" "own";
        hx = self: _: self.getHostAt "q";
        readHost = self: _: self.getNta "x" "g" "k" "hx";
      }
    ) (fx.scopeOf (mkKinds [ candidates ]) (fx.root "candidates" { defs = [ { s = { }; } ]; }));
  # An `nta` child whose own builder reads its own quotient attribute: the materialization walk
  # answers that read from the record it descends.
  walked = mkKind {
    nta.sub =
      self: id: if id == "r" then { g.b = [ (addr 0 [ "b" ]) ]; } else builtins.seq (self.get id "q") { };
  } "walked";
  walkedRun =
    evaluator:
    evaluator { } (fx.attributes // extra) (
      fx.scopeOf (mkKinds [ walked ]) (fx.root "walked" { defs = [ { b = { }; } ]; })
    );

  # What each witness answers: `{ ok; value; }`, `value` only when it answered.
  answer =
    v:
    let
      t = builtins.tryEval (builtins.deepSeq v v);
    in
    if t.success then
      {
        ok = true;
        inherit (t) value;
      }
    else
      { ok = false; };

  battery =
    m:
    let
      nest = fx.nestWith m.eval extra;
      debug = fx.nestWith m.evalDebug extra;
    in
    builtins.mapAttrs (_: answer) {
      childOwnGet = nest.get "r" "readOwn";
      candidateChildOwnGet = (candidatesRun m.eval).get "r" "readOwn";
      getNtaQuotient = nest.get "r" "readQ";
      rootGetQuotient = nest.get "r" "q";
      rootGetRepresentative = nest.getRepresentative "r" "q";
      walkOwnGet = (walkedRun m.eval).allNodeIds;
      walkNodeIds = nest.allNodeIds;
      debugGetQuotient = debug.get "r" "q";
      debugGetRepresentative = debug.getRepresentative "r" "q";
    };

  # The sites whose behaviour is a MESSAGE: `getHostAt` on a quotient attribute refuses either way,
  # and which refusal fires is the site's whole effect, so these are read on the error plane.
  hostAt = m: {
    plain =
      (fx.nestWith m.eval (
        extra
        // {
          hx = self: _: self.getHostAt "q";
          reads = self: _: self.getNta "sub" "g" "b" "hx";
        }
      )).get
        "r"
        "reads";
    candidate = (candidatesRun m.eval).get "r" "readHost";
  };

  # ── THE READERS OF THE `nta` CHANNEL ALONE, which carry no copy ──
  # The shared child reader checks the presence of the channel for each operation.
  channelReads =
    binding:
    builtins.length (
      builtins.filter builtins.isList (
        builtins.split "${binding} [(]\n[[:space:]]+if runAttributes [?] [$][{]ntaChannel[}] then" source
      )
    );
  # The walk's reader: its `get`, planted with an assertion on the name it is asked for at its own node.
  walkAnchor = "get =\n                        tid: a:\n                        if tid == id && !round.open && n ? _eval && runAttributes ? \${a} then";
  walkAnchored = builtins.length (builtins.split walkAnchorRegex source) == 3;
  walkAnchorRegex = "get =\n[[:space:]]+tid: a:\n[[:space:]]+if tid == id && !round[.]open && n [?] _eval && runAttributes [?] [$][{]a[}] then";
  walkPlanted =
    guard:
    let
      text =
        builtins.replaceStrings
          [ walkAnchor ]
          [
            "get =\n                        tid: a:\n                        assert ${guard};\n                        if tid == id && !round.open && n ? _eval && runAttributes ? \${a} then"
          ]
          source;
    in
    assert text != source;
    instantiate (builtins.replaceStrings [ "import ./" ] [ "import ${../../../lib}/" ] text);
  # Only the channel reaches it: asserting so moves no witness …
  walkOnlyChannel = battery (walkPlanted "tid != id || a == ntaChannel") == stockBattery;
  # … and CONTROL, the plant is reached: asserting the opposite moves the walk.
  walkReached =
    let
      b = battery (walkPlanted "tid != id || a != ntaChannel");
    in
    builtins.filter (n: b.${n} != stockBattery.${n}) (builtins.attrNames b);
  # The channel's premise: a hand-written circular `nta` channel is refused.
  handWrittenCircularChannel =
    answer
      (fx.nestWith genScope.eval (extra // { nta-children = q; })).allNodeIds;

  stock = instantiate (plantedText (-1));
  planted = k: instantiate (plantedText k);
  stockBattery = battery stock;
  # Restrict the misspelling to one group kind while the other sees the stock key.
  branchPlant =
    k: candidate:
    assert k == 1 || k == 2;
    instantiate (
      builtins.replaceStrings
        [ "quotientMisspelt" ]
        [
          "\${if (g._type or null) ${
            if candidate then "==" else "!="
          } structural.ntaCandidatesMarker then \"quotientMisspelt\" else \"quotient\"}"
        ]
        (plantedText k)
    );
  # Compare the complete battery so a plant crossing branches also fails.

  changes =
    m:
    let
      b = battery m;
    in
    builtins.filter (n: b.${n} != stockBattery.${n}) (builtins.attrNames b);
in
{
  inherit
    source
    matches
    carrierReads
    stock
    planted
    stockBattery
    branchPlant
    changes
    extra
    q
    hostAt
    battery
    channelReads
    walkAnchored
    walkOnlyChannel
    walkReached
    handWrittenCircularChannel
    ;
  flips = k: changes (planted k);
  sites = builtins.length matches;
  # Each site's two reads select one name.
  namesAgree = builtins.all (m: builtins.elemAt m 1 == builtins.elemAt m 2) matches;
  siteNames = map (m: builtins.elemAt m 1) matches;
  nestWith = fx.nestWith;
  inherit (fx) pos;
}
