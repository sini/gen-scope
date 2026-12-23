# THE QUOTIENT TEST READ IN PLACE — the sites whose behaviour is a message.
#
# `getHostAt` on a quotient attribute refuses whatever its three sites answer, so `tryEval` cannot
# tell a plant from the stock tree there; which refusal fires is the sites' whole effect. Each plant
# misspells one site's `quotient` in a copy of `lib/eval.nix` (`../tests/_fixtures/quotient-in-place.nix`;
# the site table and the other seven sites are `../tests/quotient-in-place.nix`). Each site is read
# on both child-record branches, so a cell also says which branch the site does NOT reach.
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
    # Site 1, the candidate branch's miss: the miss is diagnosed as an absent entry.
    test-site-1-candidate-child-misdiagnoses-the-miss = at (fx.planted 1) "candidate" // {
      expectedError = err (noEntry "candidate");
    };
    test-site-1-does-not-reach-the-plain-branch = at (fx.planted 1) "plain" // {
      expectedError = err (quotient "plain");
    };
    # Site 3, the plain branch's miss.
    test-site-3-plain-child-misdiagnoses-the-miss = at (fx.planted 3) "plain" // {
      expectedError = err (noEntry "plain");
    };
    test-site-3-does-not-reach-the-candidate-branch = at (fx.planted 3) "candidate" // {
      expectedError = err (quotient "candidate");
    };
  };
}
