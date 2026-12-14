# The demand cascade's run: what a resolver is handed, what the constructor refuses and WHEN, what
# the result says about things that produced nothing, and which claims the schedule reaches.
#
# ★ THE REFUSAL CELLS HERE PIN REACHABILITY, NOT MESSAGES. `tryEval` reports that a refusal fired
# and discards what it said, so no cell in this file can tell one refusal from another; five cells
# reporting `true` are equally satisfied by a construction with one refusal in it. What each
# refusal SAYS is asserted in `../tests-error.nix`, on the `testsError` output, where nix-unit's
# `expectedError` can read the text. The division is stated here so the reachability half is not
# read as more than it is.
#
# ★★ THE EAGERNESS CELL IS ABOUT WHERE A REFUSAL FIRES, so it is measured against a construction
# that refuses the same input LATER. `lazilyCanonicalizing` below is the constructor with its kind
# check moved into a field of the returned record — the shape that passes a malformed claim on to
# whoever eventually forces it. It is built here to be measured, never to be used, and the cells
# beside it show it is the same defect and not a different one.
{
  imports = [
    ./_cascade-claims/discipline.nix
    ./_cascade-claims/refusals-and-collisions.nix
    ./_cascade-claims/doors-and-applicability.nix
    ./_cascade-claims/records-and-diagnostics.nix
    ./_cascade-claims/schedule-and-surface.nix
  ];
}
