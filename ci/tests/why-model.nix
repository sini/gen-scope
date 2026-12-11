# The why-provenance model: `lfp` over Irr(K_Why), beside the least model it must agree with.
#
# ★ SUPPORT PARITY IS THE ORACLE THAT NEEDS NO REFERENCE. `h(x) = (x ≠ 0)` is a homomorphism from
# Irr(K_Why) to B, and a homomorphism commutes with a datalog query (Green, Karvounarakis & Tannen
# 2007), so the atoms `whyModel` derives are exactly the atoms `leastModel` derives. A model that
# drops or invents an atom fails here whatever its annotations say.
#
# ★ THE SHRINK PROGRAM IS WHY THE STOP TEST IS EQUALITY OF ANNOTATIONS. `p :- e1, e2.  q :- e1.
# p :- q.` derives `p` first through the longer body, and one round later `q` absorbs it: a loop
# that stopped at the first derivation would answer `[ [ "e1" "e2" ] ]`.
{ genScope, ... }:
let
  shrink = genScope.mkProgram [
    { head = "e1"; }
    { head = "e2"; }
    {
      head = "p";
      pos = [
        "e1"
        "e2"
      ];
    }
    {
      head = "q";
      pos = [ "e1" ];
    }
    {
      head = "p";
      pos = [ "q" ];
    }
  ];
  shrinkAnnotation = {
    e1 = [ [ "e1" ] ];
    e2 = [ [ "e2" ] ];
  };

  # F3, the cyclic fixture as gen-inspect grounds it for `reaches` from `s` over any label:
  # edges s→a s→d a→b a→d b→a, one fact per edge, the reflexive base, one rule per edge.
  edges = [
    [
      "s"
      "a"
    ]
    [
      "s"
      "d"
    ]
    [
      "a"
      "b"
    ]
    [
      "a"
      "d"
    ]
    [
      "b"
      "a"
    ]
  ];
  edgeAtom = e: "e:${builtins.elemAt e 0}:${builtins.elemAt e 1}";
  reach = d: "r:${d}";
  cyclic = genScope.mkProgram (
    map (e: { head = edgeAtom e; }) edges
    ++ [ { head = reach "s"; } ]
    ++ map (e: {
      head = reach (builtins.elemAt e 1);
      pos = [
        (reach (builtins.elemAt e 0))
        (edgeAtom e)
      ];
    }) edges
  );
  cyclicAnnotation =
    builtins.listToAttrs (
      map (e: {
        name = edgeAtom e;
        value = [ [ (edgeAtom e) ] ];
      }) edges
    )
    // {
      # the reflexive base: the node itself, or any edge it is an endpoint of
      ${reach "s"} = [
        [ "v:s" ]
        [ "e:s:a" ]
        [ "e:s:d" ]
        [ "e:b:a" ]
      ];
    };

  why = genScope.whyModel;
  shrinkModel = why shrinkAnnotation shrink;
  cyclicModel = why cyclicAnnotation cyclic;
  boundOf = program: builtins.length program.atoms + 1;
in
{
  flake.tests."engine-why-model" = {
    # Known answer: `q` absorbs the longer derivation of `p`.
    test-a-shorter-later-derivation-absorbs-the-first = {
      expr = shrinkModel.annotations.p;
      expected = [ [ "e1" ] ];
    };
    test-the-shrink-program-converges-within-its-bound = {
      expr = shrinkModel.converged && shrinkModel.work.rounds <= boundOf shrink;
      expected = true;
    };
    test-the-shrink-program-derives-what-the-least-model-derives = {
      expr = builtins.attrNames shrinkModel.derived;
      expected = builtins.attrNames (genScope.leastModel { } shrink).derived;
    };

    # Known answers on a cycle: `b → a` is absorbed, so `a` keeps its one-edge witness.
    test-a-cycle-is-absorbed = {
      expr = cyclicModel.annotations.${reach "a"};
      expected = [ [ "e:s:a" ] ];
    };
    test-two-paths-give-two-witnesses = {
      expr = cyclicModel.annotations.${reach "d"};
      expected = [
        [
          "e:a:d"
          "e:s:a"
        ]
        [ "e:s:d" ]
      ];
    };
    test-the-reflexive-row-keeps-its-base = {
      expr = cyclicModel.annotations.${reach "s"};
      expected = [
        [ "e:b:a" ]
        [ "e:s:a" ]
        [ "e:s:d" ]
        [ "v:s" ]
      ];
    };
    test-the-cyclic-program-converges-within-its-bound = {
      expr = cyclicModel.converged && cyclicModel.work.rounds <= boundOf cyclic;
      expected = true;
    };
    test-the-cyclic-program-derives-what-the-least-model-derives = {
      expr = builtins.attrNames cyclicModel.derived;
      expected = builtins.attrNames (genScope.leastModel { } cyclic).derived;
    };

    # The live control beside the refusals in `ci/tests-error.nix`: a definite program answers.
    test-a-definite-program-answers = {
      expr = builtins.attrNames shrinkModel.annotations;
      expected = [
        "e1"
        "e2"
        "p"
        "q"
      ];
    };
  };
}
