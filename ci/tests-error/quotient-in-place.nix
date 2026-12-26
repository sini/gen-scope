# THE QUOTIENT TEST READ IN PLACE — the sites whose behaviour is a message.
#
# `getHostAt` on a quotient attribute refuses whatever its two sites answer, so `tryEval` cannot
# tell a plant from the stock tree there; which refusal fires is the sites' whole effect. Each plant
# misspells one site's `quotient` in a copy of `lib/eval.nix` (`../tests/_fixtures/quotient-in-place.nix`;
# the site table and the other six sites are `../tests/quotient-in-place.nix`). A branch-only plant must leave the other child kind unchanged.
{
  genScope,
  genGraph,
  genPreludeLib,
  genAlgebra,
  ...
}:
let
  H = import ./_helpers.nix { inherit genScope genPreludeLib; };
  fx = import ../tests/_fixtures/quotient-in-place.nix {
    inherit
      genScope
      genGraph
      genPreludeLib
      genAlgebra
      ;
  };
  err = msg: {
    type = "ThrownError";
    msg = H.exactly msg;
  };
  coordinates = {
    plain = {
      name = "sub";
      key = "b";
    };
    candidate = {
      name = "x";
      key = "k";
    };
  };
  quotient =
    w:
    "gen-scope.nta: `getHostAt`: 'q' on host 'r' of NTA '${coordinates.${w}.name}' group 'g' key '${coordinates.${w}.key}' demands a raw value of a quotient-converged instance — its carrier declares `quotient = true`, so what converged is a class representative under the declared order and not a fixed point of the step; `getHostAt` reads raw values only";
  noEntry =
    w:
    "gen-scope.nta: `getHostAt`: host 'r' attribute 'q' carries no entry at NTA '${coordinates.${w}.name}' group 'g' key '${coordinates.${w}.key}'";
  rawGet = "gen-scope: self.get 'q' on 'r' demands a raw value of a quotient-converged instance — its carrier declares `quotient = true`, so what converged is a class representative under the declared order and not a fixed point of the step. Read it with `getRepresentative`, which returns it tagged.";
  at = m: w: {
    expr = (fx.hostAt m).${w};
  };
in
{
  config.flake.testsError.quotient-in-place = {
    # CONTROL: the unplanted copy refuses by the quotient text on both branches.
    test-stock-plain-child-refuses-by-the-quotient-text = at fx.stock "plain" // {
      expectedError = err (quotient "plain");
    };
    test-stock-candidate-child-refuses-by-the-quotient-text = at fx.stock "candidate" // {
      expectedError = err (quotient "candidate");
    };
    # Site 0, the host table: a quotient entry reaches the host's `get`, whose text answers instead.
    test-site-0-plain-child-reaches-the-hosts-get = at (fx.planted 0) "plain" // {
      expectedError = err rawGet;
    };
    test-site-0-candidate-child-reaches-the-hosts-get = at (fx.planted 0) "candidate" // {
      expectedError = err rawGet;
    };
    # Site 1 is shared. The unrestricted plant moves both messages.
    test-site-1-shared-candidate = at (fx.planted 1) "candidate" // {
      expectedError = err (noEntry "candidate");
    };
    test-site-1-shared-plain = at (fx.planted 1) "plain" // {
      expectedError = err (noEntry "plain");
    };
    test-site-1-candidate-child-misdiagnoses-the-miss = at (fx.branchPlant 1 true) "candidate" // {
      expectedError = err (noEntry "candidate");
    };
    test-site-1-candidate-only-does-not-reach-the-plain-branch = at (fx.branchPlant 1 true) "plain" // {
      expectedError = err (quotient "plain");
    };
    test-site-1-plain-only-plain-child-misdiagnoses-the-miss = at (fx.branchPlant 1 false) "plain" // {
      expectedError = err (noEntry "plain");
    };
    test-site-1-plain-only-does-not-reach-the-candidate-branch =
      at (fx.branchPlant 1 false) "candidate"
      // {
        expectedError = err (quotient "candidate");
      };
  };
}
