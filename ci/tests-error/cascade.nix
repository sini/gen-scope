{
  genScope,
  genPreludeLib,
  ...
}:
let
  H = import ./_helpers.nix { inherit genScope genPreludeLib; };
  inherit (H)
    mkKind
    mkKinds
    mkClaim
    resolveClaims
    exactly
    subjA
    chain
    selfFunctor
    five
    applicable
    bound
    caught
    ;

  kinds = mkKinds [
    (mkKind {
      resolve = _: _: { };
    } "l")
    (mkKind {
      resolve = _: _: { };
    } "sibling")
    (mkKind {
      below = [ "l" ];
      resolve = c: _: {
        claims = [
          (mkClaim {
            kind = "sibling";
            inherit (c) subject;
          })
        ];
      };
    } "t")
  ];
  run = claims: resolveClaims { } kinds claims;
  # One claim of kind `k` run under a registry whose `k` resolves with `resolve`.
  runResolve =
    resolve:
    (resolveClaims { } (mkKinds [ (mkKind { inherit resolve; } "k") ]) [
      (mkClaim {
        kind = "k";
        subject = subjA;
      })
    ]).resources;
  # The reserved-key arm is reachable only through a record the constructor did not build: it
  # refuses a shadowing payload itself, at the site the author wrote. A fixture built with
  # `mkClaim` would exercise the constructor and report this arm as covered without entering it.
  handBuiltShadowingClaim = {
    _type = "gen-scope/claim";
    kind = "l";
    subject = subjA;
    _reserved = [ "_path" ];
  };
  # ── THE EMISSION HALVES OF THE SAME TWO ARMS ──
  # `validate` is shared by intake and emission, but it is CALLED TWICE — once at intake and once
  # per emitted sub-claim (`lib/cascade.nix:756` and `:805`). The two intake cells enter it at the
  # first call site; the two below enter it at the second, and the messages are what tell them
  # apart: a sub-claim's path is `[0,0]` and its refusal carries the emitting claim's own chain.
  #
  # ★ THE SECOND CALL SITE WAS UNREACHED BY ANY CELL, AND THAT IS MEASURED RATHER THAN SUPPOSED:
  # deleting it outright left every cell in `#tests` green, because the intake cells only ever
  # exercise the first, and the below-membership cell above refuses at a later line on a sub-claim
  # that has already passed `validate` cleanly.
  emitKinds =
    bad:
    mkKinds [
      (mkKind {
        resolve = _: _: { };
      } "b")
      (mkKind {
        below = [ "b" ];
        resolve = _: _: { claims = [ bad ]; };
      } "a")
    ];
  runEmit =
    bad:
    resolveClaims { } (emitKinds bad) [
      (mkClaim {
        kind = "a";
        subject = subjA;
      })
    ];
  # Hand-built for the same reason `handBuiltShadowingClaim` is: the constructor refuses a
  # shadowing payload where the author writes it, so a fixture built with `mkClaim` would refuse
  # INSIDE the resolver and report the emission arm as covered without entering it.
  handBuiltShadowingEmission = {
    _type = "gen-scope/claim";
    kind = "b";
    subject = subjA;
    _reserved = [ "_path" ];
  };
in
{
  config.flake.testsError.cascade-refusals = {
    # ── THE FIVE ARMS OF THE CLAIM CHAIN, EACH BY ITS OWN TEXT ──
    test-value-that-is-not-a-claim-names-the-constructor = {
      expr = run [
        {
          kind = "l";
          subject = subjA;
        }
      ];
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.resolveClaims: value at path [0] is not a claim (build it with `mkClaim`)";
      };
    };
    # A `kind` that is not a string is refused BEFORE the registry lookup, and the message says
    # which type arrived: the lookup would otherwise index an attribute set by a list and end the
    # evaluation in the evaluator's words rather than the library's. Hand-built, because `mkClaim`
    # canonicalizes the field and refuses there — a fixture built with the constructor would never
    # reach this arm.
    test-a-kind-that-is-not-a-string-is-named-before-the-lookup = {
      expr = run [
        {
          _type = "gen-scope/claim";
          kind = [ 1 ];
          subject = subjA;
          _reserved = [ ];
        }
      ];
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.resolveClaims: claim at path [0] carries a `kind` that is a list rather than a string";
      };
    };
    test-unknown-kind-names-the-kind-and-the-path = {
      expr = run [
        (mkClaim {
          kind = "nosuchkind";
          subject = subjA;
        })
      ];
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.resolveClaims: unknown kind 'nosuchkind' at path [0]";
      };
    };
    test-reserved-payload-key-names-the-keys = {
      expr = run [ handBuiltShadowingClaim ];
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.resolveClaims: claim at path [0] (kind 'l', subject 'a-subject') shadows reserved payload key(s) [\"_path\"]";
      };
    };
    test-subject-without-identity-names-how-it-renders = {
      expr = run [
        (mkClaim {
          kind = "l";
          subject = {
            name = "no-identity";
          };
        })
      ];
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.resolveClaims: claim at path [0] (kind 'l') has a subject without id_hash (renders as 'no-identity')";
      };
    };
    # The same two arms, entered from the emission site instead. Each message carries the emitting
    # claim's chain, which is what says the refusal came from `:805` and not from `:756`.
    test-emitted-reserved-payload-key-names-the-keys-and-the-emitter = {
      expr = runEmit handBuiltShadowingEmission;
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.resolveClaims: claim at path [0,0] (kind 'b', subject 'a-subject') shadows reserved payload key(s) [\"_path\"] (emitted by claim at path [0], kind 'a', subject 'a-subject')";
      };
    };
    test-emitted-subject-without-identity-names-how-it-renders-and-the-emitter = {
      expr = runEmit (mkClaim {
        kind = "b";
        subject = {
          name = "no-id";
        };
      });
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.resolveClaims: claim at path [0,0] (kind 'b') has a subject without id_hash (renders as 'no-id') (emitted by claim at path [0], kind 'a', subject 'a-subject')";
      };
    };

    # ── THE CASCADE'S OWN REFUSAL, WHICH MUST NOT READ LIKE ANY OF THE FIVE ──
    # It names the emitting kind, the path and the `below` set, because a caller told only "bad
    # emission" has to re-derive all three from a topology the engine has already walked.
    test-emission-outside-below-names-the-emitter-the-path-and-the-set = {
      expr = run [
        (mkClaim {
          kind = "t";
          subject = subjA;
        })
      ];
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.resolveClaims: kind 't' at path [0] emitted a sub-claim of kind 'sibling' not in its `below` set [\"l\"] (emitted by claim at path [0], kind 't', subject 'a-subject')";
      };
    };

    # ── THE CONSTRUCTOR'S OWN SHADOW REFUSAL ──
    # The run's arm above fires for records it did not build; this one fires where the author is.
    # Both exist and they say different things, which is the whole point of separating them.
    test-constructor-shadow-refusal-names-the-keys-and-the-kind = {
      expr = mkClaim {
        kind = "l";
        subject = subjA;
        _path = [ 9 ];
      };
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.mkClaim: payload shadows engine field(s) [\"_path\"] (kind 'l')";
      };
    };

    # ── A KIND WITH NO RESOLVER REGISTERS, AND IS REFUSED WHERE IT IS ASKED TO ANSWER ──
    # `resolve` was total at this door, which made the registry unusable as the home of the NODE
    # kind order: a structural kind has no demand semantics and requiring it to invent one imposes a
    # vocabulary it has no use for. So the field became an option and the requirement moved to the
    # consumer — the run, where the claim naming the kind is, and where both the kind and the
    # caller's path can be named. These two cells are that move: the construction is admitted (the
    # control for that sits in `#tests`, where a kind with no resolver registers and ranks), and the
    # demand is refused with a message saying which of the two vocabularies the kind belongs to.
    test-a-claim-on-a-kind-with-no-resolver-is-refused-at-the-run = {
      expr = resolveClaims { } (mkKinds [ (mkKind { } "structural") ]) [
        (mkClaim {
          kind = "structural";
          subject = subjA;
        })
      ];
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.resolveClaims: kind 'structural' at path [0] declares no `resolve`, so it cannot answer a demand — it is a registered kind and not a demand kind";
      };
    };
    # An explicit null and an omitted field are one case, which is the sentinel's whole cost and its
    # whole point: nothing legitimate is collapsed, because null is not a resolver on any reading.
    test-an-explicitly-null-resolver-is-refused-the-same-way = {
      expr =
        resolveClaims { }
          (mkKinds [
            (mkKind {
              resolve = null;
            } "structural")
          ])
          [
            (mkClaim {
              kind = "structural";
              subject = subjA;
            })
          ];
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.resolveClaims: kind 'structural' at path [0] declares no `resolve`, so it cannot answer a demand — it is a registered kind and not a demand kind";
      };
    };
    # ── THE SPAWN DECLARATION'S OWN REFUSAL, AT THE DOOR ──
    # A produced kind outside the host's `below` set is what a non-descending expansion IS, and it
    # is refused where the record is built rather than when the spawn fires. That is the whole
    # difference between an expansion that is checked and one that cannot be written.
    test-a-spawn-outside-the-hosts-below-set-is-refused-at-construction = {
      expr = mkKind {
        below = [ "low" ];
        spawns.sideways.produced = "sideways";
        spawns.sideways.builder = _self: _id: { };
      } "host";
      expectedError = {
        type = "ThrownError";
        msg = exactly ''gen-scope.mkKind: kind 'host' declares a spawn producing kind(s) ["sideways"] that its `below` set ["low"] does not carry. A spawn's produced kind must be BELOW its host's, which is what makes the expansion descend a rank that strictly decreases — declare the kind in `below`, or spawn a kind that is already there.'';
      };
    };
    # A spawn declared on a kind with NO `below` at all is the same refusal reached from the other
    # side, and it is the ordinary shape of the mistake: an author writes the builder and forgets
    # that the order is what licenses it.
    test-a-spawn-with-no-below-at-all-is-refused = {
      expr = mkKind {
        spawns.child.produced = "child";
        spawns.child.builder = _self: _id: { };
      } "host";
      expectedError = {
        type = "ThrownError";
        msg = exactly ''gen-scope.mkKind: kind 'host' declares a spawn producing kind(s) ["child"] that its `below` set [] does not carry. A spawn's produced kind must be BELOW its host's, which is what makes the expansion descend a rank that strictly decreases — declare the kind in `below`, or spawn a kind that is already there.'';
      };
    };
    # A PRESENT but unusable `resolve` is a different reason and says so, mirroring the registry's
    # own two reasons at the construction site. Without this arm the constructor would build a
    # record that its own registry then refuses — the door and the intake disagreeing about the
    # same field.
    test-constructor-refuses-a-resolve-that-cannot-be-applied = {
      expr = mkKind {
        resolve = 5;
      } "k";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.mkKind: kind 'k' declares a `resolve` that cannot be applied (it is a int)";
      };
    };
    test-constructor-refuses-a-functor-resolve-returning-a-non-function-by-name = {
      expr = mkKind { resolve = five; } "k";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.mkKind: kind 'k' declares a `resolve` that cannot be applied (it is a set)";
      };
    };
    test-constructor-refusal-of-a-functor-resolve-returning-a-non-function-is-catchable = caught (
      mkKind { resolve = five; } "k"
    );
    test-constructor-refuses-a-self-returning-resolve-naming-the-bound = {
      expr = mkKind { resolve = selfFunctor; } "k";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.mkKind: kind 'k' declares a `resolve` that cannot be applied (it is ${bound})";
      };
    };
    test-constructor-refuses-a-33-level-resolve-naming-the-bound = {
      expr = mkKind { resolve = chain 33 (_: _: { }); } "k";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.mkKind: kind 'k' declares a `resolve` that cannot be applied (it is ${bound})";
      };
    };
    test-applicable-resolves-are-served-as-their-lambda = {
      expr = map runResolve (applicable (_: _: { resources.r = "ran"; }));
      expected = builtins.genList (_: runResolve (_: _: { resources.r = "ran"; })) 4;
    };
    # LIVE CONTROL, same suite, same constructor: an arm that was ALREADY named and catchable still
    # is. Without it the three cells above are equally consistent with a constructor that refuses
    # everything, and the fix would read as green while having broken the door.
    test-constructor-still-refuses-dedupKey-without-fold-control = {
      expr = mkKind {
        resolve = _: { };
        dedupKey = _: "d";
      } "k";
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.mkKind: kind 'k' declares `dedupKey` without `foldFragments` (a fold is required to merge grouped fragments)";
      };
    };
    # ── THE REGISTRY NAMES THE ENTRY AND THE FIELD ──
    # A run projects `resolve`, `dedupKey` and `foldFragments` at points where no refusal can follow, so
    # their absence is decided at registration. The message has to carry BOTH coordinates a caller
    # needs — which entry, and which field — because a registry is a list and "one of these is not
    # a kind" leaves the caller to bisect it.
    test-registry-names-the-entry-and-the-missing-field = {
      expr = mkKinds [
        {
          _type = "gen-scope/kind-declaration";
          name = "ghost";
          below = [ ];
          dedupKey = null;
          foldFragments = null;
        }
      ];
      expectedError = {
        type = "ThrownError";
        msg = exactly ''gen-scope.mkKinds: not every entry is a kind declaration: ["entry 0 carries no `resolve` field"]'';
      };
    };

    # ── THE PASS-THROUGH DOOR NAMES THE ENTRY'S KEY, WHICH IS HOW THE RUN INDEXES IT ──
    # A registry handed over whole may hold kinds no fold minted, so the run asks the same question
    # of its entries. The key is what the message carries — not the record's own
    # `name` field — because the key is what a claim's `kind` resolves through, and on a forged
    # record the two need not agree.
    test-pass-through-door-names-the-entry-key-and-the-missing-field = {
      expr = resolveClaims { } {
        kinds = {
          l = {
            _type = "gen-scope/kind";
            name = "l";
            below = [ ];
            depth = 0;
            belowKinds = { };
            dedupKey = null;
            foldFragments = null;
          };
        };
      } [ ];
      expectedError = {
        type = "ThrownError";
        msg = exactly ''gen-scope.resolveClaims: the kind set holds entries that are not minted kinds: ["`l` carries no `resolve` field"]'';
      };
    };

    # ── APPLICABILITY IS NAMED AS SUCH, NOT AS A MISSING FIELD ──
    # A caller whose resolver is an integer and one whose resolver is absent have different bugs
    # and must not read the same message.
    test-a-resolve-that-cannot-be-applied-says-so = {
      expr = mkKinds [
        {
          _type = "gen-scope/kind-declaration";
          name = "l";
          below = [ ];
          resolve = 42;
          spawns = { };
          dedupKey = null;
          foldFragments = null;
          kindValue = null;
        }
      ];
      expectedError = {
        type = "ThrownError";
        msg = exactly ''gen-scope.mkKinds: not every entry is a kind declaration: ["entry 0 carries a `resolve` that cannot be applied"]'';
      };
    };
    # ── THE OTHER NINE REASONS THE REGISTRY CAN GIVE, EACH BY ITS OWN TEXT ──
    # `notAKind` is an eleven-arm chain and its answer is the whole of what either registry door
    # renders, so an arm whose text no cell reads can be reworded into any other arm's and
    # nothing here notices. Each arm names a different field, or a different defect in the same
    # field, and the repair differs with it — which is the rule that decides what gets a pin,
    # applied arm by arm rather than to the chain as a whole.
    test-a-non-record-entry-is-named-by-its-type = {
      expr = mkKinds [ 42 ];
      expectedError = {
        type = "ThrownError";
        msg = exactly ''gen-scope.mkKinds: not every entry is a kind declaration: ["entry 0 is a int rather than a kind declaration"]'';
      };
    };
    # A record that could be a kind but never met the constructor, which is a different repair
    # from a value that could not be one at all.
    test-a-record-without-the-constructor-marker-says-so = {
      expr = mkKinds [ { } ];
      expectedError = {
        type = "ThrownError";
        msg = exactly ''gen-scope.mkKinds: not every entry is a kind declaration: ["entry 0 was not built by `mkKind`"]'';
      };
    };
    test-a-name-that-is-not-a-string-is-named-as-such = {
      expr = mkKinds [
        {
          _type = "gen-scope/kind-declaration";
          name = 42;
        }
      ];
      expectedError = {
        type = "ThrownError";
        msg = exactly ''gen-scope.mkKinds: not every entry is a kind declaration: ["entry 0 carries a `name` that is not a string"]'';
      };
    };
    # The container and its elements are two repairs, and the folds' refusals draw the same line
    # for the same reason.
    test-a-below-that-is-not-a-list-names-the-container = {
      expr = mkKinds [
        {
          _type = "gen-scope/kind-declaration";
          name = "l";
          below = 42;
        }
      ];
      expectedError = {
        type = "ThrownError";
        msg = exactly ''gen-scope.mkKinds: not every entry is a kind declaration: ["entry 0 carries a `below` that is not a list"]'';
      };
    };
    test-a-below-holding-a-non-string-names-the-element = {
      expr = mkKinds [
        {
          _type = "gen-scope/kind-declaration";
          name = "l";
          below = [ 42 ];
        }
      ];
      expectedError = {
        type = "ThrownError";
        msg = exactly ''gen-scope.mkKinds: not every entry is a kind declaration: ["entry 0 carries a `below` holding a name that is not a string"]'';
      };
    };
    # `below` is the ordered list of what a kind produces, and a host's spawn kinds compose in its
    # order, so a kind named twice in it is refused by name at `mkKind` and at the `mkKinds` door.
    test-a-below-naming-a-kind-twice-is-refused-by-name = {
      expr = mkKind {
        below = [
          "member"
          "agent"
          "member"
        ];
      } "host";
      expectedError = {
        type = "ThrownError";
        msg = exactly ''gen-scope.mkKind: kind 'host' declares ["member"] more than once in `below`. `below` is the ordered list of the kinds this kind produces, and a host's spawned children compose in its order, so a kind is at one position or not listed; name each once.'';
      };
    };
    test-a-hand-built-below-naming-a-kind-twice-is-refused-at-the-door = {
      expr = mkKinds [
        {
          _type = "gen-scope/kind-declaration";
          name = "l";
          below = [
            "m"
            "m"
          ];
        }
      ];
      expectedError = {
        type = "ThrownError";
        msg = exactly ''gen-scope.mkKinds: not every entry is a kind declaration: ["entry 0 carries a `below` naming a kind more than once"]'';
      };
    };
    # The other two missing-field arms. WHICH field is absent is the coordinate the caller acts
    # on, and the three arms are interchangeable without it: a registry is a list, and a message
    # naming the entry but not the field leaves the caller bisecting a record they already wrote.
    test-a-missing-spawns-names-that-field = {
      expr = mkKinds [
        {
          _type = "gen-scope/kind-declaration";
          name = "l";
          below = [ ];
          resolve = _: _: { };
        }
      ];
      expectedError = {
        type = "ThrownError";
        msg = exactly ''gen-scope.mkKinds: not every entry is a kind declaration: ["entry 0 carries no `spawns` field"]'';
      };
    };
    test-a-missing-dedupkey-names-that-field = {
      expr = mkKinds [
        {
          _type = "gen-scope/kind-declaration";
          name = "l";
          below = [ ];
          resolve = _: _: { };
          spawns = { };
        }
      ];
      expectedError = {
        type = "ThrownError";
        msg = exactly ''gen-scope.mkKinds: not every entry is a kind declaration: ["entry 0 carries no `dedupKey` field"]'';
      };
    };
    test-a-missing-fold-names-that-field = {
      expr = mkKinds [
        {
          _type = "gen-scope/kind-declaration";
          name = "l";
          below = [ ];
          resolve = _: _: { };
          spawns = { };
          dedupKey = null;
        }
      ];
      expectedError = {
        type = "ThrownError";
        msg = exactly ''gen-scope.mkKinds: not every entry is a kind declaration: ["entry 0 carries no `foldFragments` field"]'';
      };
    };
    # ── THE APPLICABILITY ARMS, WHOSE RECORDS THE SUPPORTED CONSTRUCTOR ITSELF BUILDS ──
    # `mkKind` decides that `name` is a string, that `below` is a list of them, and that
    # `dedupKey` and `foldFragments` are declared TOGETHER. It says nothing about what any of the three
    # function-valued fields ARE, so a record carrying an integer where a resolver belongs is
    # built by the constructor and refused after it — which is as true of the `resolve` arm
    # pinned above as of these two. The fixtures below use `mkKind` rather than a forged record
    # to keep that reachable-as-documented reading on the page.
    test-a-dedupkey-that-cannot-be-applied-says-so = {
      expr = mkKinds [
        (mkKind {
          resolve = _: _: { };
          dedupKey = 42;
          foldFragments = _: _: { };
        } "l")
      ];
      expectedError = {
        type = "ThrownError";
        msg = exactly ''gen-scope.mkKinds: not every entry is a kind declaration: ["entry 0 carries a `dedupKey` that is neither null nor applicable"]'';
      };
    };
    test-a-fold-that-cannot-be-applied-says-so = {
      expr = mkKinds [
        (mkKind {
          resolve = _: _: { };
          dedupKey = _: "k";
          foldFragments = 42;
        } "l")
      ];
      expectedError = {
        type = "ThrownError";
        msg = exactly ''gen-scope.mkKinds: not every entry is a kind declaration: ["entry 0 carries a `foldFragments` that is neither null nor applicable"]'';
      };
    };

    # ── A RESOLVER'S ANSWER NAMES THE KIND AND THE PATH ──
    # Both halves. What the evaluator would have said instead — "expected a set but found a list" —
    # names no library, no kind and no path, and for the silent half it says nothing at all.
    test-a-result-that-is-not-a-set-names-the-kind-and-the-path = {
      expr =
        resolveClaims { }
          (mkKinds [
            (mkKind {
              resolve = _: _: [ 1 ];
            } "g")
          ])
          [
            (mkClaim {
              kind = "g";
              subject = {
                id_hash = "id-a";
              };
            })
          ];
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.resolveClaims: kind 'g' at path [0] returned a list rather than an attribute set";
      };
    };
    test-a-container-of-the-wrong-type-names-which-container = {
      expr =
        resolveClaims { }
          (mkKinds [
            (mkKind {
              resolve = _: _: { resources = [ 1 ]; };
            } "g")
          ])
          [
            (mkClaim {
              kind = "g";
              subject = {
                id_hash = "id-a";
              };
            })
          ];
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.resolveClaims: kind 'g' at path [0] returned a `resources` that is a list rather than an attribute set";
      };
    };
    # ── THE UNRECOGNISED KEY NAMES ITSELF, THE CLOSED SET, THE KIND AND THE PATH ──
    # A caller reading this acts on it by fixing a spelling, and only the key and the set they may
    # spell tell them which one — a boolean says a resolver was refused and leaves them to find out
    # which of its keys this library does not read.
    test-an-unrecognised-result-key-names-the-key-and-the-closed-set = {
      expr =
        resolveClaims { }
          (mkKinds [
            (mkKind {
              resolve = _: _: { resourcez.ok = 1; };
            } "g")
          ])
          [
            (mkClaim {
              kind = "g";
              subject = {
                id_hash = "id-a";
              };
            })
          ];
      expectedError = {
        type = "ThrownError";
        msg = exactly ''gen-scope.resolveClaims: kind 'g' at path [0] returned unrecognised result key(s) ["resourcez"]: this record is closed to ["resources","wiring","claims"], and a key outside that set is read by nothing here — correct the spelling or drop it'';
      };
    };
    # An identity that is present but cannot be an attribute name is named as such, distinctly from
    # one that is absent — two different bugs for the caller.
    test-an-unusable-id-hash-is-named-distinctly-from-a-missing-one = {
      expr =
        resolveClaims { }
          (mkKinds [
            (mkKind {
              resolve = _: _: { };
            } "g")
          ])
          [
            (mkClaim {
              kind = "g";
              subject = {
                id_hash = [ 1 ];
                name = "s";
              };
            })
          ];
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-scope.resolveClaims: claim at path [0] (kind 'g') has a subject whose id_hash is a list rather than a string (renders as 's')";
      };
    };

    # ── THE BOUND: ARITY, WHICH NO PREDICATE IN THIS LANGUAGE DECIDES ──
    # A one-argument resolver is applicable, is applied, and its RESULT is applied again — so it
    # fails with the same uncatchable type error a non-function does. It is the one member of the
    # uncatchable class left open, and it is asserted here rather than described, because a bound
    # nothing measures is a bound nobody notices closing or widening.
    test-a-wrong-arity-resolver-is-not-refused-and-this-is-the-bound = {
      expr =
        resolveClaims { }
          (mkKinds [
            (mkKind {
              resolve = x: x;
            } "l")
          ])
          [
            (mkClaim {
              kind = "l";
              subject = {
                id_hash = "id-a";
              };
            })
          ];
      # ★ `tryEval` does NOT hold this — that is the whole reason the class matters — but
      # nix-unit's `expectedError` catches at a level `tryEval` does not reach, which is what
      # makes the bound assertable instead of merely described.
      expectedError = {
        type = "TypeError";
        msg = ".*attempt to call something which is not a function.*";
      };
    };

    # ── LIVE CONTROL, SAME INVOCATION ──
    # An `expected` cell inside an `expectedError` output on purpose: a control has to run in the
    # same invocation as the thing it controls, or it controls nothing. Without it the six cells
    # above are consistent with a cascade that refuses every input it is given.
    test-control-a-legal-claim-resolves = {
      expr =
        (run [
          (mkClaim {
            kind = "l";
            subject = subjA;
          })
        ]).unrun;
      expected = [ ];
    };
  };
}
