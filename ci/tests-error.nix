# THE SECOND TEST OUTPUT — cells whose subject is an ERROR MESSAGE, and why they cannot live in
# `flake.tests`.
#
# Two subjects are here, split from their own suites' non-refusal cells by the SHAPE of the
# assertion rather than by what they are about: the cascade's five refusals, argued below, and the
# minting entry's, whose non-refusal cells are `flake.tests.minting` in `tests/mint.nix` and whose
# fixtures both files read from `tests/_fixtures/mint.nix`.
#
# The cascade refuses five different things about a claim, and a caller must act differently on
# each: a value that is not a claim is a construction bug, an unknown kind is a registration bug, a
# shadowed engine field is a payload bug, a subject with no identity is a data bug, and an emission
# outside the emitter's `below` set is a topology bug. THAT each refuses is a boolean and `tryEval`
# can assert it. WHICH one refused is a claim about the message, and `tryEval` returns
# `{ success, value }` and discards the text — so a suite of five booleans is equally satisfied by a
# construction with one refusal in it, and a reworded message regresses nothing that any cell reads.
# nix-unit's `expectedError` is the assertion for that, and this is where it goes.
#
# ★ WHY A SECOND OUTPUT RATHER THAN A SECOND SUITE. The batch asserter behind `checks.default`
# evaluates `t.expr == t.expected` UNCONDITIONALLY and quantifies over `config.flake.tests` and
# nothing else, so a cell with no `expected` and a throwing `expr` CRASHES that gate rather than
# failing it. Hosting these on `flake.testsError` puts them outside that quantifier while keeping
# them live on the nix-unit path. The split is structural, not conventional: this file is not under
# `./tests`, which is the whole of `testModules`, so nothing about which cells land in which output
# depends on a filter predicate or an ignore convention.
#
#   nix-unit --flake ./ci#tests        # the suites
#   nix-unit --flake ./ci#testsError   # these cells
#
# ★★ `expectedError.msg` IS SEARCHED, NOT WHOLE-MATCHED, so a pattern that names a prefix of the
# message passes against a message that says something else after it — which would make these cells
# agree with the very rewording they exist to catch. Every pattern over a message THIS LIBRARY
# COMPOSES is therefore anchored at both ends and built by ESCAPING THE LITERAL TEXT rather than by
# hand: a hand-written pattern is one forgotten backslash away from a metacharacter matching
# something it was meant to spell.
#
# ★ EVALUATOR-OWNED MESSAGES ARE OUTSIDE THAT RULE — notably the arity bound cell
# (`test-a-wrong-arity-resolver-is-not-refused-and-this-is-the-bound` in `cascade-refusals`,
# `./tests-error/cascade.nix`). Its message is the EVALUATOR'S, not this library's: it renders the
# offending value, including a thunk placeholder and an attribute set whose printed form is the
# evaluator's business and not a contract anyone here owns. Anchoring it would pin this suite to the
# internals of a renderer no clause in this repository governs, so it matches on the invariant part
# — the error's own sentence — and says so. The rule above is about messages we author; such cells
# assert ones we merely receive.
#
# This facade imports the per-concern error-plane modules under `./tests-error/` (shared helpers
# live in `./tests-error/_helpers.nix`).
{
  imports = [
    ./tests-error/cascade.nix
    ./tests-error/folds.nix
    ./tests-error/minting.nix
    ./tests-error/well-founded.nix
    ./tests-error/doors-and-surface.nix
    ./tests-error/graph-and-nodes.nix
    ./tests-error/eval-and-registry.nix
    ./tests-error/nta.nix
    ./tests-error/nta-cursor.nix
    ./tests-error/spawn-and-nta-modes.nix
    ./tests-error/circular.nix
    ./tests-error/quotient-in-place.nix
    ./tests-error/scc.nix
    ./tests-error/calculus-and-resolution.nix
    ./tests-error/codomain-and-contracts.nix
    ./tests-error/edges-channel.nix
    ./tests-error/non-set-decls.nix
    ./tests-error/one-id-two-hosts.nix
    ./tests-error/claims-domain.nix
  ];
}
