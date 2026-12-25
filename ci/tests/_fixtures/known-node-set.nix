# Circular rounds over a node set whose listing cannot grow, and the graphs beside it where it can.
# Read by `../scc-round.nix` (values) and `../../tests-error/scc.nix` (messages). Some of these
# programs abort uncatchably in a round that lists its graph, so every entry is a lazy field.
{ genScope }:
let
  try =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "REFUSED";
  sorted = builtins.sort builtins.lessThan;
  setOf =
    xs:
    builtins.attrNames (
      builtins.listToAttrs (
        map (name: {
          inherit name;
          value = null;
        }) xs
      )
    );
  sets = {
    bottom = [ ];
    leq = a: b: builtins.all (x: builtins.elem x b) a;
    height = 4;
    quotient = false;
  };
  base = {
    imports = _: _: [ ];
    marks = _: _: [ ];
    children = _: _: { };
  };
  # a node's own id, and what the nodes it `reads` answer
  gather = genScope.circular { carrier = sets; } (
    self: id: _:
    setOf ([ id ] ++ builtins.concatMap (d: self.get d "c") ((self.node id).decls.reads or [ ]))
  );
  on = genScope.circular { carrier = sets; } (_: _: _: [ "on" ]);
  # one host `h` of a kind built from `decl`
  host =
    decl: reads: attrs:
    genScope.eval { } (base // attrs) (
      genScope.mkRoots {
        kinds = genScope.mkKinds [
          (genScope.mkKind { } "leaf")
          (genScope.mkKind decl "host")
        ];
        kindById.h = "host";
        decls.h = { inherit reads; };
      }
    );
  kid = _: id: if id == "h" then { g.k = [ ]; } else { };
  kidId = genScope.mintNtaId {
    host = "h";
    name = "kid";
    group = "g";
    key = "k";
  };
  two =
    attrs:
    genScope.eval { } (removeAttrs base [ "children" ] // attrs) (
      genScope.mkRoots {
        decls = {
          a = { };
          b = { };
        };
      }
    );
  # hand-built: `nodeOrder` leaves out `x`, which `top` selects
  handBuilt =
    genScope.eval { }
      (
        base
        // {
          c = gather;
          children = self: id: if id == "top" then { x = self.node "x"; } else { };
        }
      )
      {
        nodeOrder = [ "top" ];
        nodes = {
          top = {
            id = "top";
            parent = null;
            kind = null;
            decls.reads = [ "x" ];
          };
          x = {
            id = "x";
            parent = null;
            kind = null;
            decls = { };
          };
        };
      };
  # `c` reads `children`, and `children` reads `c`: a cycle, with a circular member on it. `order` is
  # the declaration order of the nodes.
  looped =
    order:
    let
      needs = {
        top = [ "x" ];
        x = [ "y" ];
        y = [ ];
      };
    in
    genScope.eval { } (
      base
      // {
        children =
          self: id:
          if id != "top" then
            { }
          else
            builtins.listToAttrs (
              map (name: {
                inherit name;
                value = self.node name;
              }) (self.get id "c")
            );
        c = genScope.circular { carrier = sets; } (
          self: id: _:
          setOf (
            needs.${id} ++ builtins.concatMap (n: needs.${n}) (builtins.attrNames (self.get id "children"))
          )
        );
      }
    ) (genScope.mkRoots { parentGraph = genScope.graph.nodes order; });
  # `y` is selected exactly when `c` does not hold it: the pair has no solution
  unsolvable =
    genScope.eval { }
      (
        base
        // {
          children =
            self: id:
            if id == "top" && !(builtins.elem "y" (self.get id "c")) then { y = self.node "y"; } else { };
          c = genScope.circular { carrier = sets; } (
            self: _: _:
            builtins.attrNames (self.get "top" "children")
          );
        }
      )
      (
        genScope.mkRoots {
          parentGraph = genScope.graph.nodes [
            "top"
            "y"
          ];
        }
      );
  # The same selector, read through `channel` by a step that keeps its previous value.
  accumulating =
    channel:
    let
      names = v: if channel == "children" then builtins.attrNames v else v;
      selected = self: id: if id == "top" && !(builtins.elem "y" (self.get id "c")) then [ "y" ] else [ ];
      e =
        genScope.eval { }
          (
            base
            // {
              c = genScope.circular { carrier = sets; } (
                self: _: old:
                setOf (old ++ names (self.get "top" channel))
              );
              ${channel} =
                if channel == "children" then
                  self: id:
                  builtins.listToAttrs (
                    map (name: {
                      inherit name;
                      value = self.node name;
                    }) (selected self id)
                  )
                else
                  selected;
            }
          )
          (
            genScope.mkRoots {
              parentGraph = genScope.graph.nodes [
                "top"
                "y"
              ];
            }
          );
    in
    {
      c = e.get "top" "c";
      selected = names (e.get "top" channel);
    };
  # `a` selects `x` under a record carrying `field`; `c` reads through that record
  carrying =
    field: attrs:
    (genScope.eval { }
      (
        base
        // {
          children = self: id: if id == "a" then { x = self.node "x" // field self; } else { };
          d = truth (
            _: _: _:
            true
          );
          c = truth (
            self: _: _:
            (self.get "a" "children").x.extra
          );
        }
        // attrs
      )
      (
        genScope.mkRoots {
          parentGraph = genScope.graph.nodes [
            "a"
            "x"
          ];
        }
      )
    ).get
      "a"
      "c";
  truth = genScope.circular {
    carrier = {
      bottom = false;
      leq = a: b: !a || b;
      height = 1;
      quotient = false;
    };
  };
  withContext = "p" + builtins.substring 0 0 (builtins.toFile "ctx" "ctx");
  contextual =
    genScope.eval { }
      (
        base
        // {
          c =
            genScope.circular
              {
                carrier = {
                  bottom = "";
                  leq = a: b: a == "" || a == b;
                  height = 1;
                  quotient = false;
                };
              }
              (
                _: id: _:
                if builtins.hasContext id then "context" else "plain"
              );
        }
      )
      (
        genScope.mkRoots {
          parentGraph = genScope.graph.overlay (genScope.graph.node withContext) (
            genScope.graph.node "${withContext}2"
          );
        }
      );
  # twelve nodes of height 1: the answer at n0 needs twelve levels
  size = 12;
  ints = builtins.genList (i: i) size;
  chainScope = genScope.mkRoots {
    decls = builtins.listToAttrs (
      map (i: {
        name = "n${toString i}";
        value.next = if i == size - 1 then null else "n${toString (i + 1)}";
      }) ints
    );
  };
  chain = genScope.eval { } (
    base
    // {
      c =
        genScope.circular
          {
            carrier = {
              bottom = false;
              leq = a: b: !a || b;
              height = 1;
              quotient = false;
            };
          }
          (
            self: id: _:
            let
              inherit ((self.node id).decls) next;
            in
            if next == null then true else self.get next "c"
          );
      rising =
        genScope.circular
          {
            carrier = {
              bottom = 0;
              leq = a: b: a <= b;
              height = 1;
              quotient = false;
            };
          }
          (
            _: _: prev:
            prev + 1
          );
    }
  ) chainScope;
  audit = host { below = [ "leaf" ]; } [ ] {
    c = on;
    children = self: id: if self.get id "c" == [ ] then { } else { };
  };
  onDemandDecl = {
    nta.kid = kid;
    ntaOnDemand = [ "kid" ];
  };
  ghost = two {
    c = gather;
    children = _: id: if id == "a" then { ghost = { }; } else { };
  };
  bare = two { c = gather; };
  # `top` selects `x` when `test` holds of the body's reader; `c` reads that selection
  selecting =
    attrs: test:
    genScope.eval { }
      (
        base
        // attrs
        // {
          children = self: id: if id == "top" && test self then { x = self.node "x"; } else { };
          c = genScope.circular { carrier = sets; } (
            self: _: _:
            builtins.attrNames (self.get "top" "children")
          );
        }
      )
      (
        genScope.mkRoots {
          parentGraph = genScope.graph.overlay (genScope.graph.node "top") (genScope.graph.node "x");
        }
      );
  # an on-demand child's `children` body and its host's `c` read each other; no listing meets the child
  belowOnDemand =
    genScope.eval { }
      (
        base
        // {
          children =
            self: id:
            if id == kidId && builtins.elem "x" (self.get "h" "c") then { x = self.node "x"; } else { };
          c = genScope.circular { carrier = sets; } (
            self: id: _:
            if id == "h" then setOf ([ "x" ] ++ builtins.attrNames (self.get kidId "children")) else [ ]
          );
        }
      )
      (
        genScope.mkRoots {
          kinds = genScope.mkKinds [
            (genScope.mkKind { } "leaf")
            (genScope.mkKind onDemandDecl "host")
          ];
          kindById = {
            h = "host";
            x = "leaf";
          };
        }
      );
  # an earlier node selects the node whose id carries context, under the id's text
  selectedContext =
    genScope.eval { }
      (
        base
        // {
          children =
            self: id:
            if id == "a" then
              { ${builtins.unsafeDiscardStringContext withContext} = self.node withContext; }
            else
              { };
          c =
            genScope.circular
              {
                carrier = {
                  bottom = "";
                  leq = a: b: a == "" || a == b;
                  height = 1;
                  quotient = false;
                };
              }
              (
                _: id: _:
                if id == "a" || builtins.hasContext id then "context" else "plain"
              );
        }
      )
      (
        genScope.mkRoots {
          parentGraph = genScope.graph.overlay (genScope.graph.node "a") (genScope.graph.node withContext);
        }
      );
  # `needs` holds a cycle (x <-> y) and `z` is needed by nobody. `closure` is what a node needs,
  # transitively; `top` lists its closure as its children. No attribute here depends on itself.
  witness =
    let
      needs = {
        top = [ "x" ];
        x = [ "y" ];
        y = [ "x" ];
        z = [ ];
      };
      e =
        genScope.eval { }
          {
            imports = _: _: [ ];
            marks = _: _: [ ];
            children =
              self: id:
              if !((self.node id).decls.bundle or false) then
                { }
              else
                builtins.listToAttrs (
                  map (name: {
                    inherit name;
                    value = self.node name;
                  }) (self.get id "closure")
                );
            closure = genScope.circular { carrier = sets; } (
              self: id: _:
              setOf (builtins.concatMap (d: [ d ] ++ self.get d "closure") (self.node id).decls.needs)
            );
          }
          (
            genScope.mkRoots {
              kinds = genScope.mkKinds [ (genScope.mkKind { } "unit") ];
              kindById = builtins.mapAttrs (_: _: "unit") needs;
              decls = builtins.mapAttrs (n: v: {
                needs = v;
                bundle = n == "top";
              }) needs;
            }
          );
    in
    {
      closure = e.get "top" "closure";
      children = builtins.attrNames (e.get "top" "children");
      unrelated = e.get "z" "closure";
      nodes = e.allNodeIds;
    };
  # A step that flips for ever under an order that cannot tell the two values apart: only the
  # settlement check at the bound refuses it, and its text prints the bound.
  flipping =
    let
      ev = genScope.eval { } {
        children = _: _: { };
        c =
          genScope.circular
            {
              carrier = {
                bottom = false;
                leq = _: _: true;
                height = 1;
                quotient = false;
              };
            }
            (
              _: _: prev:
              !prev
            );
      };
      node = id: {
        inherit id;
        parent = null;
        kind = null;
        decls = { };
      };
    in
    {
      pair =
        (ev (
          genScope.mkRoots {
            parentGraph = genScope.graph.overlay (genScope.graph.node "a") (genScope.graph.node "b");
          }
        )).get
          "a"
          "c";
      repeated =
        (ev {
          nodeOrder = [
            "a"
            "b"
            "b"
          ];
          nodes = {
            a = node "a";
            b = node "b";
          };
        }).get
          "a"
          "c";
    };
in
{
  inherit witness;
  constantRead = {
    c = audit.get "h" "c";
    ids = audit.allNodeIds;
  };
  spawnedChild =
    (host {
      below = [ "leaf" ];
      spawns.l = {
        produced = "leaf";
        builder = _: id: { "${id}-l" = { }; };
      };
    } [ "h-l" ] { c = gather; }).get
      "h"
      "c";
  listedFamily = builtins.length ((host { nta.kid = kid; } [ kidId ] { c = gather; }).get "h" "c");
  # one listed family beside one built on demand: the graph still grows
  listedBesideOnDemand = builtins.length (
    (host {
      nta.kid = kid;
      nta.far = _: _: { g.k = [ ]; };
      ntaOnDemand = [ "far" ];
    } [ kidId ] { c = gather; }).get
      "h"
      "c"
  );
  # only an on-demand family: the listed graph does not grow
  onDemandOnly =
    (host onDemandDecl [ ] {
      c = on;
      children = self: id: if self.get id "c" == [ ] then { } else { };
    }).get
      "h"
      "c";
  unregisteredSelection = {
    round = try (ghost.get "a" "c");
    read = try (builtins.attrNames (ghost.get "a" "children"));
    listed = try ghost.allNodeIds;
  };
  noChildren = {
    round = try (bare.get "a" "c");
    listed = try bare.allNodeIds;
  };
  omittedFromOrder = handBuilt.get "top" "c";
  mutualRead =
    (looped [
      "top"
      "x"
      "y"
    ]).get
      "top"
      "c";
  mutualReadReversed =
    let
      e = looped [
        "y"
        "x"
        "top"
      ];
    in
    builtins.seq (builtins.attrNames (e.get "top" "children")) (e.get "top" "c");
  accumulatedSelection = {
    children = accumulating "children";
    imports = accumulating "imports";
  };
  unsolvableSelection = unsolvable.get "top" "c";
  valueInAChildRecord = {
    direct = carrying (self: { extra = self.get "a" "d"; }) { };
    throughAnOrdinaryAttribute = carrying (self: { extra = self.get "a" "p"; }) {
      p = self: id: self.get id "d";
    };
    unread = carrying (_: { extra = throw "a field no step reads"; }) {
      c = truth (
        self: _: _:
        (self.get "a" "children") ? x
      );
    };
    inDecls = carrying (self: { decls.on = self.get "a" "c"; }) {
      c = truth (
        self: _: prev:
        prev || !(self.get "a" "children").x.decls.on
      );
    };
  };
  storeContext = [
    (contextual.get withContext "c")
    (contextual.get "${withContext}2" "c")
  ];
  chainTop = chain.get "n0" "c";
  flippingPair = flipping.pair;
  # a quotient attribute opens no round
  quotientRead =
    (selecting {
      q = genScope.circular {
        carrier = sets // {
          quotient = true;
        };
      } (_: _: _: [ "on" ]);
    } (self: (self.getRepresentative "top" "q").representative != [ ])).get
      "top"
      "c";
  besideAnOnDemandChild = belowOnDemand.get "h" "c";
  # no cycle: `c` reads `children`, `children` reads `d`, `d` reads nothing
  acyclicReadThroughChildren =
    (selecting { d = genScope.circular { carrier = sets; } (_: _: _: [ "on" ]); } (
      self: self.get "top" "d" != [ ]
    )).get
      "top"
      "c";
  # refused by the height check, long before the bound
  risingForever = chain.get "n0" "rising";
  # `a` and `b` select each other: a round answers, a listing never ends
  mutualSelection =
    (two {
      c = gather;
      children = self: id: if id == "a" then { b = self.node "b"; } else { a = self.node "a"; };
    }).get
      "a"
      "c";
  selectedStoreContext = [
    (selectedContext.get "a" "c")
    (selectedContext.get withContext "c")
  ];
  # control: a step reads `children` that read no circular attribute
  plainChildren = (selecting { } (_: true)).get "top" "c";
  orderIsTheListing = sorted chainScope.nodeOrder == sorted chain.allNodeIds;
  flippingWithARepeatedId = flipping.repeated;
}
