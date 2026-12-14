# Shared error-plane helpers and cross-concern fixtures for `ci/tests-error/*.nix`.
{ genScope, genPreludeLib }:
let
  inherit (genScope)
    circular
    mkKind
    mkKinds
    mkClaim
    resolveClaims
    ;
  # The message, pinned to the byte. `escapeRegex` is the prelude's own and its metacharacter set
  # is byte-identical to nixpkgs', so what is anchored below is the text as written above it.
  exactly = msg: "^" + genPreludeLib.escapeRegex msg + "$";
  # gen-prelude's refusal text, composed with this library's own literal door, field and accepted
  # set: every assertion kept, none of gen-prelude's wording copied.
  inherit (genPreludeLib) refusals;
  subjA = {
    id_hash = "id-a";
    name = "a-subject";
  };
  # A caller function is admitted by what Nix can apply (gen-prelude `isApplicable`, the fuelled
  # `__functor` walk): a functor Nix cannot apply is refused by the door's name, catchably; one whose
  # walk exhausts the bound is refused naming it; what Nix applies is served as its lambda twin.
  chain = n: leaf: if n == 0 then leaf else { __functor = _: chain (n - 1) leaf; };
  selfFunctor =
    let
      s = {
        __functor = self: self;
      };
    in
    s;
  five = {
    __functor = _: 5;
  };
  # what Nix applies as `leaf`: nested, a functor-valued `__functor`, 32 steps, stacked
  # `setFunctionArgs` (nixpkgs' encoding, written out)
  applicable = leaf: [
    { __functor = _: { __functor = _: leaf; }; }
    {
      __functor = {
        __functor = _: _: leaf;
      };
    }
    (chain 32 leaf)
    {
      __functor = _: {
        __functor = _: leaf;
        __functionArgs = { };
      };
      __functionArgs = { };
    }
  ];
  bound = "a functor that reaches no function within 32 `__functor` steps";
  caught = expr: {
    expr = (builtins.tryEval (builtins.deepSeq expr true)).success;
    expected = false;
  };
in
{
  inherit
    circular
    mkKind
    mkKinds
    mkClaim
    resolveClaims
    exactly
    refusals
    subjA
    chain
    selfFunctor
    five
    applicable
    bound
    caught
    ;
}
