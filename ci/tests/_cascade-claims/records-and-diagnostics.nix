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
    subjA
    runWith
    ;

  # ── WHAT A RESOLVER HANDS BACK ──
  # ★ NO FORGERY ANYWHERE BELOW. Every fixture here is an ordinary `mkKind` through the ordinary
  # door — which is what separates this class from the earlier ones, where reaching the defect
  # meant hand-writing a marker record.
  runReturning =
    resolver:
    resolveClaims { }
      (mkKinds [
        (mkKind {
          resolve = resolver;
        } "g")
      ])
      [
        (mkClaim {
          kind = "g";
          subject = subjA;
        })
      ];
  # ── SUBJECT IDENTITY THAT IS PRESENT BUT NOT USABLE ──
  # `id_hash` becomes an attribute name in the result, so a non-string one is a type error where
  # the result is assembled — with no mention of the claim that supplied it.
  runWithSubject =
    subject:
    resolveClaims { }
      (mkKinds [
        (mkKind {
          resolve = _: _: { resources.ok = 1; };
        } "g")
      ])
      [
        (mkClaim {
          kind = "g";
          inherit subject;
        })
      ];
  runWithSubjectId =
    h:
    resolveClaims { }
      (mkKinds [
        (mkKind {
          resolve = _: _: { resources.ok = 1; };
        } "g")
      ])
      [
        (mkClaim {
          kind = "g";
          subject = {
            id_hash = h;
            name = "s";
          };
        })
      ];
in
{
  flake.tests.cascade-claims = {
    # ── WHAT A RESOLVER HANDS BACK IS DECIDED WHERE IT IS RETURNED ──
    # THE LOUD HALF: a present container of the wrong type is read by `attrNames` or `imap0`, which
    # is a type error carrying no library, no kind and no path. `didThrow` reporting true is the
    # evidence it is a named refusal now.
    test-resources-that-is-a-list-refused = {
      expr = didThrow (
        runReturning (
          _: _: {
            resources = [
              1
              2
            ];
          }
        )
      );
      expected = true;
    };
    test-resources-that-is-a-string-refused = {
      expr = didThrow (runReturning (_: _: { resources = "s"; }));
      expected = true;
    };
    test-wiring-that-is-a-string-refused = {
      expr = didThrow (runReturning (_: _: { wiring = "s"; }));
      expected = true;
    };
    test-claims-that-is-an-int-refused = {
      expr = didThrow (runReturning (_: _: { claims = 42; }));
      expected = true;
    };
    # ★ THE SILENT HALF, AND IT IS THE WORSE ONE. A resolver returning a list, a number or null is
    # a type error nowhere: every field is read through an `or` default, so all three fire and the
    # claim contributes nothing — with no throw and no report, byte-identical to a resolver that
    # returned an empty set deliberately. The control two cells down is that identical output.
    test-a-result-that-is-a-list-refused = {
      expr = didThrow (runReturning (_: _: [ 1 ]));
      expected = true;
    };
    test-a-result-that-is-an-int-refused = {
      expr = didThrow (runReturning (_: _: 42));
      expected = true;
    };
    test-a-result-that-is-null-refused = {
      expr = didThrow (runReturning (_: _: null));
      expected = true;
    };
    # CONTROL — a resolver that legitimately produces nothing still runs, and its output is what
    # the silent half was indistinguishable from.
    test-control-a-resolver-returning-an-empty-set-still-runs = {
      expr = (runReturning (_: _: { })).resources.g;
      expected = { };
    };

    # ── THE RECORD IS CLOSED, AND `{ }` IS WHAT SAYS THE CLOSURE IS ON THE KEYS ──
    # A misspelled field is read by nothing, so the claim contributed nothing and said nothing —
    # the same vanish the arms above close, reached through membership rather than through shape.
    # The two cells sit under the empty-set control deliberately: the control is the reason this
    # check quantifies over KEYS and not over the record, and it is asserted in the same run.
    test-an-unrecognised-result-key-refused = {
      expr = didThrow (runReturning (_: _: { resourcez.ok = 1; }));
      expected = true;
    };
    # An unrecognised key travelling WITH a known one is still refused: the check is over the whole
    # key set, so a record that half-works does not buy the misspelling a pass.
    test-an-unrecognised-key-beside-a-known-one-refused = {
      expr = didThrow (
        runReturning (
          _: _: {
            resources.ok = 1;
            wirings = { };
          }
        )
      );
      expected = true;
    };
    # CONTROL — the three known keys together, which is the widest legitimate record there is, and
    # it runs. Without this the cells above are equally satisfied by a check that refuses every
    # record with a key in it.
    test-control-all-three-known-keys-together-still-run = {
      expr =
        (runReturning (
          _: _: {
            resources.ok = 1;
            wiring = { };
            claims = [ ];
          }
        )).resources.g;
      expected = {
        ok = 1;
      };
    };
    test-control-a-resolver-producing-resources-still-runs = {
      expr = (runReturning (_: _: { resources.ok = 1; })).resources.g;
      expected = {
        ok = 1;
      };
    };
    # ★ THE LIMIT ON THE OTHER SIDE OF THE SAME BOUNDARY, ASSERTED RATHER THAN ONLY WRITTEN DOWN.
    # The answer's SHAPE is decided here; the VALUES inside it are not. A function-valued fragment
    # is CARRIED, not refused — which is what "conformance of a fragment is not established here"
    # means, stated as a cell so that building plain-data conformance later has to change something
    # visible rather than quietly narrowing a documented limit.
    test-a-function-valued-fragment-is-carried-and-that-is-the-limit = {
      expr = builtins.isFunction (runReturning (_: _: { resources.frag = (x: x); })).resources.g.frag;
      expected = true;
    };
    # The two halves of the boundary in one place: the same run that carries that fragment refuses
    # a `resources` whose container is wrong.
    test-control-the-shape-half-still-refuses-beside-it = {
      expr = didThrow (runReturning (_: _: { resources = [ 1 ]; }));
      expected = true;
    };

    # CONTROL — the three containers in their legitimate forms, including `wiring` as a LIST, which
    # the accumulator accepts and a naive attrset-only check would have refused.
    test-control-wiring-as-a-list-is-accepted = {
      expr =
        builtins.attrNames
          (runReturning (
            c: _: {
              wiring = [
                {
                  inherit (c) subject;
                  wiring.port = 1;
                }
              ];
            }
          )).wiring;
      expected = [ "id-a" ];
    };

    # ── AN IDENTITY THAT IS PRESENT BUT NOT USABLE AS ONE ──
    # `id_hash` becomes an attribute name when the result is keyed by subject, so a non-string one
    # aborts where the result is assembled rather than where the claim was written.
    test-subject-id-hash-that-is-a-list-refused = {
      expr = didThrow (runWithSubjectId [ 1 ]);
      expected = true;
    };
    test-subject-id-hash-that-is-an-int-refused = {
      expr = didThrow (runWithSubjectId 42);
      expected = true;
    };
    test-control-a-string-id-hash-runs = {
      expr = builtins.attrNames (runWithSubjectId "id-a").wiring;
      expected = [ "id-a" ];
    };

    # ── A REFUSAL MUST BE ABLE TO RENDER ITS OWN SUBJECT ──
    # ★★ EVERY SUBJECT IN THE FIVE CELLS BELOW CARRIES NO `name` AND NO `rendered` — unlike the
    # identity cells further up, which supply a name and are the known-member controls. That is the shape the identity arm
    # exists to catch, and it is the shape that makes the arm's own message unbuildable: the
    # renderer fell through to the raw `id_hash`, so constructing the diagnostic coerced the very
    # non-string the diagnostic was about. A refusal that cannot render its subject is the same
    # abort wearing a different stack, and a fixture that supplies a `name` never sees it.
    test-bare-subject-with-a-list-id-hash-refuses-rather-than-aborting = {
      expr = didThrow (runWithSubject {
        id_hash = [ 1 ];
      });
      expected = true;
    };
    test-bare-subject-with-an-int-id-hash-refuses-rather-than-aborting = {
      expr = didThrow (runWithSubject {
        id_hash = 42;
      });
      expected = true;
    };
    test-bare-subject-with-an-attrset-id-hash-refuses-rather-than-aborting = {
      expr = didThrow (runWithSubject {
        id_hash = {
          a = 1;
        };
      });
      expected = true;
    };
    test-bare-subject-with-a-null-id-hash-refuses-rather-than-aborting = {
      expr = didThrow (runWithSubject {
        id_hash = null;
      });
      expected = true;
    };
    # A non-string `name` is a SECOND route into the same interpolation: the renderer prefers `name`
    # over `id_hash`, so a subject carrying both unrenderable reaches it through the earlier arm.
    test-a-non-string-name-does-not-break-the-refusal = {
      expr = didThrow (runWithSubject {
        id_hash = [ 1 ];
        name = [ 9 ];
      });
      expected = true;
    };
    # KNOWN-MEMBER CONTROLS — a renderable `name` or `rendered` makes the message buildable, which
    # is why the with-`name` fixture never exposed the defect.
    test-control-a-subject-with-a-name-still-refuses = {
      expr = didThrow (runWithSubject {
        id_hash = [ 1 ];
        name = "has-a-name";
      });
      expected = true;
    };
    test-control-a-subject-with-rendered-still-refuses = {
      expr = didThrow (runWithSubject {
        id_hash = 42;
        rendered = "has-rendered";
      });
      expected = true;
    };

    # ── A DIAGNOSTIC MUST NOT RENDER A VALUE IT DID NOT CHOOSE ──
    # `toJSON` aborts on anything containing a function at any depth, so a message that renders
    # caller data can kill the evaluation it was written to explain.
    test-a-kind-that-is-not-a-string-refuses-before-the-lookup = {
      expr = didThrow (runWith [
        {
          _type = "gen-scope/claim";
          kind = [ 1 ];
          subject = subjA;
          _reserved = [ ];
        }
      ]);
      expected = true;
    };
    test-a-reserved-channel-holding-a-function-still-refuses = {
      expr = didThrow (runWith [
        {
          _type = "gen-scope/claim";
          kind = "leaf";
          subject = subjA;
          _reserved = [ (x: x) ];
        }
      ]);
      expected = true;
    };
    test-a-dedupkey-returning-a-function-still-refuses = {
      expr = didThrow (
        resolveClaims { }
          (mkKinds [
            (mkKind {
              dedupKey = _: (x: x);
              foldFragments = _: es: (builtins.head es).value;
              resolve = _: _: { resources.ok = 1; };
            } "g")
          ])
          [
            (mkClaim {
              kind = "g";
              subject = subjA;
            })
          ]
      );
      expected = true;
    };
    # CONTROL — a dedupKey returning a plain non-string still refuses, and one returning a string
    # still runs, so the cell above is about the RENDERING and not about the check.
    test-control-a-dedupkey-returning-an-int-refuses = {
      expr = didThrow (
        resolveClaims { }
          (mkKinds [
            (mkKind {
              dedupKey = _: 42;
              foldFragments = _: es: (builtins.head es).value;
              resolve = _: _: { resources.ok = 1; };
            } "g")
          ])
          [
            (mkClaim {
              kind = "g";
              subject = subjA;
            })
          ]
      );
      expected = true;
    };
    test-control-a-dedupkey-returning-a-string-runs = {
      expr =
        (resolveClaims { }
          (mkKinds [
            (mkKind {
              dedupKey = _: "k";
              foldFragments = _: es: (builtins.head es).value;
              resolve = _: _: { resources.ok = 1; };
            } "g")
          ])
          [
            (mkClaim {
              kind = "g";
              subject = subjA;
            })
          ]
        ).resources.g;
      expected = {
        ok = 1;
      };
    };
  };
}
