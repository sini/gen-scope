# `resolve opts` BOUND ONCE AND APPLIED PER START — what binding changes and what it must not.
#
# The application `resolve opts` holds `wf`'s derivative automaton, so `r = resolve opts;` applied as
# `r self from` per start shares it across starts. Binding must change cost alone: never a value,
# never when a failure fires, never what a published value can hold. The cost side is the
# `resolve-shared-across-starts` process cell (`tests-process.nix`), and the refusal text side its
# `resolve-shared-refusal` cell. Here:
#   · bind      — binding a resolution whose `wf` term throws forces nothing: the automaton is
#                 unfolded on demand, by a walk, never by the binding.
#   · isolate   — a refusal one start reaches leaves another start's answers under the same `r`, and
#                 those answers equal the unshared form's. The refusal is shown live (`cOk` false).
#   · inert     — every data output of `resolve` under `r` (two starts, modes `reachable` and
#                 `witnesses`) serialises, `deepSeq`s and is `==` to a separately built copy, and
#                 its serialisation equals the unshared form's: no published value holds `r`.
{ genScope, ... }:
let
  S = genScope;
  keys = [
    "a"
    "b"
    "c"
    "bad"
  ];
  # `a —e→ b`, `c —e→ bad`; `bad`'s marks are a string, which the walk refuses when it reaches them.
  g = S.eval { parseParent = _: null; } {
    children = _: _: { };
    marks = _: v: if v == "bad" then "notalist" else [ ];
    edges-e =
      _: v:
      if v == "a" then
        [ "b" ]
      else if v == "c" then
        [ "bad" ]
      else
        [ ];
  } (S.mkRoots { parentGraph = S.vertices keys; });
  wf = S.wellFormed {
    alphabet = [ "e" ];
    expression = "e*";
  };
  opts = {
    inherit wf;
    dataFilter = _: true;
  };
  r = S.resolve opts;
  rw = S.resolve (opts // { mode = "witnesses"; });
  nodes = res: map (a: a.node) res.answers;
  # The WHOLE result record, so a field a later revision adds is in reach: `withheld` is the one
  # function of the published record (of a node id), replaced by its value at the start, the data it
  # publishes. Selecting the fields by name would leave a planted function field unread.
  data = s: res: res // { withheld = res.withheld s; };
  starts = [
    "a"
    "b"
  ];
  outputs = reach: wit: {
    reach = map (s: data s (reach g s)) starts;
    wit = map (s: data s (wit g s)) starts;
  };
  shared = _: outputs r rw;
  unshared = _: outputs (S.resolve opts) (S.resolve (opts // { mode = "witnesses"; }));
  digest = o: builtins.hashString "sha256" (builtins.toJSON o);
in
{
  flake.tests.resolve-sharing = {
    test-bind-a-resolution-whose-wf-term-throws-forces-nothing = {
      expr = builtins.seq (S.resolve (
        opts
        // {
          wf = wf // {
            term = throw "resolve-sharing: the wf term was forced by the binding";
          };
        }
      )) "bound";
      expected = "bound";
    };
    test-isolate-a-refusal-from-one-start-leaves-another-start-under-the-same-binding = {
      expr =
        let
          cOk = (builtins.tryEval (builtins.deepSeq (r g "c").answers true)).success;
        in
        {
          inherit cOk;
          a = builtins.seq cOk (nodes (r g "a"));
          aUnshared = nodes (S.resolve opts g "a");
        };
      expected = {
        cOk = false;
        a = [
          "a"
          "b"
        ];
        aUnshared = [
          "a"
          "b"
        ];
      };
    };
    # Two separately built copies, so no pointer shortcut decides `==`.
    test-inert-every-output-under-a-binding-serialises-and-equals-the-unshared-form = {
      expr =
        let
          o = shared null;
        in
        builtins.deepSeq o {
          sameAsUnshared = digest o == digest (unshared null);
          eq = o == shared null;
        };
      expected = {
        sameAsUnshared = true;
        eq = true;
      };
    };
  };
}
