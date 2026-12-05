# Algebraic graph primitives (Mokhov, 2017).
#
# Four core operations: empty, vertex, overlay, connect.
# Overlay is commutative, associative, idempotent.
# Connect distributes over overlay; cross-product edges.
# Vertices may contain duplicates; dedup is deferred to mkRoots where
# it is cheap via genAttrs (exploits Mokhov's algebraic idempotence: x + x = x).
let
  empty = {
    nodes = [ ];
    edges = [ ];
  };

  # ── A NODE IS A STRING, AT EVERY CONSTRUCTOR THAT TAKES ONE (den-hoag-7gp66 OQ13 arm a) ──
  # A non-string node is refused by the name of the constructor it was handed to, catchably, ahead
  # of the record that would carry it: one `isString` per node when the singleton graph is forced,
  # and no thunk beside the node. The message names the type and never the value: interpolating a
  # non-string is the coercion abort the refusal exists to replace.
  #
  # ★ THIS IS THE ONE BINDING THE REFUSAL ADDS TO THIS LET. Every binding here is a thunk allocated
  # when the library is instantiated, whatever the caller then reads, so each derived constructor
  # binds its own door-named singleton in a let LOCAL to it, paid only by a caller that forces it.
  vertexAt =
    door: id:
    if builtins.isString id then
      {
        nodes = [ id ];
        edges = [ ];
      }
    else
      throw "gen-scope.${door}: got ${builtins.typeOf id}, expected a node identifier (a string)";
  vertex = vertexAt "vertex";

  # Mokhov's connect: cross-product edges from all vertices in g1 to all in g2.
  connect = g1: g2: {
    nodes = g1.nodes ++ g2.nodes;
    edges =
      g1.edges
      ++ g2.edges
      ++ builtins.concatMap (
        a:
        map (b: {
          from = a;
          to = b;
        }) g2.nodes
      ) g1.nodes;
  };

  # Monoidal overlay: commutative, associative, idempotent.
  overlay = g1: g2: {
    nodes = g1.nodes ++ g2.nodes;
    edges = g1.edges ++ g2.edges;
  };

  # Derived constructors.
  # Monoidal overlay is associative and its carrier is the free monoid on lists, so folding it over
  # `gs` and concatenating the segments in one pass are the SAME VALUE — including sequence, which
  # this library's declared vertex order makes observable. The fold form re-copies its accumulator
  # per element and is quadratic in the segments of ONE call; this one is linear in them.
  # Constructors that RECURSE through `overlays` (`tree`, and `forest` through it) carry their own
  # cost at depth, which this does not address.
  overlays = gs: {
    nodes = builtins.concatMap (g: g.nodes) gs;
    edges = builtins.concatMap (g: g.edges) gs;
  };
  vertices =
    let
      v = vertexAt "vertices";
    in
    vs: overlays (map v vs);
  edge =
    let
      v = vertexAt "edge";
    in
    from: to: connect (v from) (v to);
  edges =
    let
      v = vertexAt "edges";
      e = from: to: connect (v from) (v to);
    in
    es: overlays (map (x: e x.from x.to) es);
  # Mokhov 2017 §5.1: path xs = edges (zip xs (tail xs)). O(n). `circuit` is the same walk under
  # its own name, closed back to its head.
  path =
    let
      v = vertexAt "path";
      e = from: to: connect (v from) (v to);
      es = ps: overlays (map (x: e x.from x.to) ps);
    in
    vs:
    if vs == [ ] then
      empty
    else if builtins.length vs == 1 then
      v (builtins.head vs)
    else
      es (
        builtins.genList (i: {
          from = builtins.elemAt vs i;
          to = builtins.elemAt vs (i + 1);
        }) (builtins.length vs - 1)
      );
  circuit =
    let
      v = vertexAt "circuit";
      e = from: to: connect (v from) (v to);
      es = ps: overlays (map (x: e x.from x.to) ps);
    in
    vs0:
    if vs0 == [ ] then
      empty
    else
      let
        vs = vs0 ++ [ (builtins.head vs0) ];
      in
      es (
        builtins.genList (i: {
          from = builtins.elemAt vs i;
          to = builtins.elemAt vs (i + 1);
        }) (builtins.length vs - 1)
      );
  # Mokhov 2017 §5.1 defines star as center→leaves. Inverted here: leaves→center.
  # Convention: parent edges point from child to parent.
  star =
    let
      v = vertexAt "star";
      vs = leaves: overlays (map v leaves);
    in
    center: leaves: connect (vs leaves) (v center);
  # `connect` is associative, so folding it over the singleton vertices and emitting the cross
  # product in one indexed pass are the SAME VALUE — vertex sequence and edge sequence included.
  # The fold form re-copied the edge list it had built so far at every one of the n steps and paid
  # Theta(n^3) to emit Theta(n^2); this one allocates its output and nothing else.
  #
  # ★ THE QUADRATIC IS THE OUTPUT AND IS NOT THE DEFECT. A clique on n vertices HAS n(n-1)/2 edges,
  # so 2.00 is the floor here, unlike `overlays` above where linear is. The accumulator was the
  # whole of the excess. `ci/bench/graph-clique.sh` holds this arm to 2.05 per doubling and holds
  # the prior fold, kept there as a third arm, to EXCEEDING the same budget in the same run.
  #
  # The index form is also what carries the duplicate tolerance stated at the top of this file: it
  # reads positions rather than values, so a `vs` carrying the same id twice yields the same edge
  # multiset the fold did rather than a silently deduplicated one.
  clique =
    vs:
    let
      n = builtins.length vs;
      bad = builtins.filter (v: !builtins.isString v) vs;
    in
    if bad != [ ] then
      throw "gen-scope.clique: got ${builtins.typeOf (builtins.head bad)}, expected a node identifier (a string)"
    else
      {
        nodes = vs;
        edges = builtins.concatMap (
          j:
          builtins.genList (i: {
            from = builtins.elemAt vs i;
            to = builtins.elemAt vs j;
          }) j
        ) (builtins.genList (j: j) n);
      };
  # Construct graph from recursive tree structure (Mokhov 2017 §5.1).
  # Input: { root: string, children: [tree] } where tree = { root, children }.
  tree =
    let
      v = vertexAt "tree";
      vs = leaves: overlays (map v leaves);
      st = center: leaves: connect (vs leaves) (v center);
      go =
        t:
        let
          childRoots = map (c: c.root) t.children;
          childGraphs = map go t.children;
        in
        overlays ([ (st t.root childRoots) ] ++ childGraphs);
    in
    go;
  # Construct graph from a list of trees (forest).
  forest =
    let
      v = vertexAt "forest";
      vs = leaves: overlays (map v leaves);
      st = center: leaves: connect (vs leaves) (v center);
      go =
        t:
        let
          childRoots = map (c: c.root) t.children;
          childGraphs = map go t.children;
        in
        overlays ([ (st t.root childRoots) ] ++ childGraphs);
    in
    ts: overlays (map go ts);
  # Flip all edge directions.
  transpose = graph: {
    inherit (graph) nodes;
    edges = map (e: {
      from = e.to;
      to = e.from;
    }) graph.edges;
  };
  # Membership predicates.
  hasVertex = v: graph: builtins.elem v graph.nodes;
  hasEdge =
    from: to: graph:
    builtins.any (e: e.from == from && e.to == to) graph.edges;
  # Graph removal operations.
  removeVertex = v: induce (x: x != v);
  removeEdge = efrom: eto: graph: {
    inherit (graph) nodes;
    edges = builtins.filter (e: !(e.from == efrom && e.to == eto)) graph.edges;
  };

  # Map over vertices.
  gmap = f: graph: {
    nodes = map f graph.nodes;
    edges = map (e: {
      from = f e.from;
      to = f e.to;
    }) graph.edges;
  };

  # Filter to subgraph matching predicate.
  induce = pred: graph: {
    nodes = builtins.filter pred graph.nodes;
    edges = builtins.filter (e: pred e.from && pred e.to) graph.edges;
  };

in
{
  inherit
    empty
    vertex
    connect
    overlay
    overlays
    vertices
    edge
    edges
    path
    circuit
    star
    clique
    tree
    forest
    gmap
    induce
    transpose
    hasVertex
    hasEdge
    removeVertex
    removeEdge
    ;
}
