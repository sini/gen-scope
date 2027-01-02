# gen-scope

[![CI](https://github.com/sini/gen-scope/actions/workflows/ci.yml/badge.svg)](https://github.com/sini/gen-scope/actions/workflows/ci.yml) [![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](https://opensource.org/licenses/MIT) [![Sponsor](https://img.shields.io/badge/Sponsor-%E2%9D%A4-pink?logo=github)](https://github.com/sponsors/sini)

Demand-driven Higher-Order Attribute Grammar evaluator over algebraic scope graphs, implemented as a pure Nix library.

gen-scope is a **hybrid HOAG/RAG** evaluator: Higher-Order Attribute Grammars (Vogt et al., 1989) for dynamic node synthesis, Reference Attribute Grammars (Hedin, 2000) for cross-node references via import edges. It leverages Nix's native lazy evaluation for attribute computation, memoization, and cycle detection — we do not build an AG evaluator, Nix **is** the evaluator.

gen-scope is generic. It has no knowledge of NixOS, aspects, policies, or system configuration. It provides evaluation machinery; consumers define what to compute.

**gen-scope is scope-engine** — owner testimony, 2026-08-18, verbatim. `github:sini/scope-engine` and `github:sini/gen-scope` name the same repository; there is no divergent second implementation.

Beside the evaluator it carries a second, independent concern: **the well-founded engine**, which computes the meaning of a rule program with negation (Van Gelder, Ross & Schlipf 1991) — including the third verdict, `UNDEFINED`, for the contested cycles a stratified semantics leaves without one. See [The well-founded engine](#the-well-founded-engine).

It also carries the **staged minting entry**, which builds a scope graph rather than evaluating one: a fixed emitter list in, vertices under their own identifiers and one labelled edge per relatum out, each relatum resolved against the identities that strictly earlier passes settled. See [Staged minting](#staged-minting).

And it carries a fourth concern, **the demand cascade**, which resolves a multiset of claims down a kind registry's depth measure: claims in, provisioned resources and published wiring out, with the record of how. See [The demand cascade](#the-demand-cascade).

## Table of Contents

- [Overview](#overview)
- [Gen Ecosystem](#gen-ecosystem)
- [Usage](#usage)
- [Core Insight](#core-insight)
- [Terminology](#terminology)
- [Example](#example)
- [HOAG: Dynamic Tree Expansion](#hoag-dynamic-tree-expansion)
- [API Reference](#api-reference)
  - [eval](#eval)
  - [evalDebug](#evaldebug)
  - [evalWarm](#evalwarm)
  - [The structural partition](#the-structural-partition)
  - [Read sets: derived, never declared](#read-sets-derived-never-declared)
  - [mkRoots](#buildroots)
  - [Algebraic Graph Construction](#algebraic-graph-construction)
  - [Attribute Combinators](#attribute-combinators)
  - [Structural Queries](#structural-queries)
- [The well-founded engine](#the-well-founded-engine)
  - [The construction, and the two arms behind the door](#the-construction-and-the-two-arms-behind-the-door)
  - [Iterative encodings, and the accumulator discipline](#iterative-encodings-and-the-accumulator-discipline)
  - [Ceilings](#ceilings)
  - [The partition, the bound, and the warning the result carries](#the-partition-the-bound-and-the-warning-the-result-carries)
  - [The ordered fold](#the-ordered-fold)
- [Staged minting](#staged-minting)
  - [The three vocabularies](#the-three-vocabularies)
  - [The identity key set](#the-identity-key-set)
  - [A pass is a stratum, and the set it resolves against is frozen](#a-pass-is-a-stratum-and-the-set-it-resolves-against-is-frozen)
  - [The two refusals](#the-two-refusals)
  - [What the entry does not do](#what-the-entry-does-not-do)
- [The demand cascade](#the-demand-cascade)
  - [The registry, and what registration decides](#the-registry-and-what-registration-decides)
  - [The claim](#the-claim)
  - [The schedule is the measure](#the-schedule-is-the-measure)
  - [What the result is total on](#what-the-result-is-total-on)
  - [The trace](#the-trace)
  - [What the registry does not establish](#what-the-registry-does-not-establish)
- [The fold vocabulary](#the-fold-vocabulary)
- [The stratification driver](#the-stratification-driver)
- [Performance](#performance)
- [Testing](#testing)
- [Theoretical Foundations](#theoretical-foundations)

## Overview

gen-scope evaluates **attributes** over a tree of **nodes**. You supply two things: a set of root nodes (minimal descriptors `{ id, kind, parent, decls, labelledEdges }`) and a set of attribute definitions — each a function `self: id: value` that computes one attribute of one node, free to read other attributes through the `self` accessor. `eval` returns an **accessor record** whose fields destructure the evaluated tree:

| Accessor                                                          | Reads                | Returns                                                                                                 |
| ----------------------------------------------------------------- | -------------------- | ------------------------------------------------------------------------------------------------------- |
| `result.node id`                                                  | structural data      | the node descriptor `{ id, kind, parent, decls, labelledEdges }`                                        |
| `result.get id attrName`                                          | a computed attribute | the demand-driven, memoized attribute value                                                             |
| `result.getNta …`                                                 | —                    | Bound to no node: refuses by name. A body's reader carries the bound form — see below the table         |
| `result.ntaCursor …`                                              | —                    | Unbound. Taking a prefix binds no node. A terminal read raises the same refusal as `result.getNta`.     |
| `result.getHostAt …`                                              | —                    | Bound to no node: refuses by name. An `nta` child's reader carries the bound form — see below the table |
| `result.allNodes` / `allNodesWhere` / `subtreeOf` / `nodesOfKind` | the whole tree       | flat materializations (Tier 2)                                                                          |

Evaluation is **demand-driven**: an attribute computes only when `get` reads it, and each result is memoized on a co-located `_eval` cache carried by its own node (see [Core Insight](#core-insight)). Two access tiers matter for cost — **Tier 1** navigation (`node`, `get`) is O(1)/O(depth); **Tier 2** materialization (`allNodes`) forces the full tree at O(n).

The tree is not fixed. **`derived-children` grows the node set on demand** — the HOAG half, declared on the kind it expands from ([HOAG: Dynamic Tree Expansion](#hoag-dynamic-tree-expansion)) — while `children` **selects** among the nodes the scope already carries. Cross-node references travel along **import edges** resolved by the one resolution calculus (`resolve`) and read in reverse by the same calculus over the converse, `direction = "inbound"` (the RAG half). The convergence of mutually-recursive attributes is driven by `circular` (least-fixed-point iteration over a declared carrier, Söderberg & Hedin 2013 §4.1) — the loop primitive consumers build their fold on top of.

## Gen Ecosystem

| Library                                              | Role                                                                                                                   |
| ---------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------- |
| [gen-prelude](https://github.com/sini/gen-prelude)   | Pure nixpkgs-lib-free utility base (builtins re-exports + vendored lib utils)                                          |
| [gen-algebra](https://github.com/sini/gen-algebra)   | Pure primitives (record, either, intensional identity)                                                                 |
| [gen-types](https://github.com/sini/gen-types)       | Clean-room MIT structural type checker (leaf/poly checkers; `verify: v → null\|err`)                                   |
| [gen-merge](https://github.com/sini/gen-merge)       | Byte-mode module merge engine (`evalModuleTree`, byte-identical to nixpkgs `lib.evalModules` over the priority subset) |
| [gen-schema](https://github.com/sini/gen-schema)     | Typed registries (kinds, instances, collections, refs); re-hosted on gen-merge                                         |
| [gen-aspects](https://github.com/sini/gen-aspects)   | Aspect type system (traits, classification, dispatch); re-hosted on gen-merge                                          |
| [gen-scope](https://github.com/sini/gen-scope)       | **This lib** — HOAG scope-graph evaluator (demand-driven, \_eval memoization, circular attributes)                     |
| [gen-graph](https://github.com/sini/gen-graph)       | Accessor-based graph query combinators (traversal, condensation, phaseOrder)                                           |
| [gen-select](https://github.com/sini/gen-select)     | Selector algebra (pattern matching over graph positions)                                                               |
| [gen-bind](https://github.com/sini/gen-bind)         | Module binding (inject external args into NixOS modules)                                                               |
| [gen-dispatch](https://github.com/sini/gen-dispatch) | Relational rule dispatch STEP (stratified phases, conflict resolution)                                                 |
| [gen-memo](https://github.com/sini/gen-memo)         | The incremental plane — decides reuse, never evaluates (change propagation, AFFECTED set)                              |

## Usage

gen-scope is **Class B**: nixpkgs-lib-free, depending on [gen-prelude](https://github.com/sini/gen-prelude) (pure, zero-input), [gen-graph](https://github.com/sini/gen-graph), [gen-identity](https://github.com/sini/gen-identity) and [gen-algebra](https://github.com/sini/gen-algebra). Every concern here is pure list/attr combinators + builtins — no module system, no `nixpkgs.lib`, enforced by the `purity` suite over the library source. The flake exposes a single `.lib` value output.

None of the three siblings is the evaluator's. The **gen-graph** dependency is the engine's: the well-founded engine consumes that library's one published SCC-partition front door rather than carrying a second partitioner, because reverse reachability and the condensation are its concern. The **gen-identity** dependency is [staged minting](#staged-minting)'s: that library is the identity authority's home — a dependency-free leaf — and the one function it supplies reaches the minting module by injection from `lib/default.nix` rather than by that module importing a library of its own. The **gen-algebra** dependency is the kind value's: a kind's gen-schema value is admitted and compared through that library's mark readers (`hasMark`, `markOf`), from the library that authors the `__mint` tagged sum, never by reading `__mint` raw. **gen-schema is not a dependency**: nothing here reads it, and a declared-and-unread input is a second pin of a library this one never evaluates. A `follows` a CONSUMER writes over gen-scope is load-bearing for the same reason a leaf mint is — two instances of a library in one evaluation are two formulas for the same node.

```nix
# flake.nix
{
  inputs.gen-scope.url = "github:sini/gen-scope";
  outputs = { gen-scope, nixpkgs, ... }:
    let engine = gen-scope.lib;
    in { /* ... */ };
}

# Or without flakes (all four inputs auto-derived from the pinned flake.lock):
let engine = import ./gen-scope { };
in { /* ... */ }
```

## Core Insight

Nix attrset VALUES are lazy but KEYS are eager. Function application is never memoized. The only way to get O(1) attribute access is an attrset entry.

**The solution:** Co-locate the memoization cache (`_eval`) ON each node. When a parent's `children` attribute materializes child nodes, each child is wrapped with `_eval` — a lazy attrset of that child's attribute computations. The cache is distributed across the tree, not centralized.

## Terminology

| Term             | Definition                                                                                                          |
| ---------------- | ------------------------------------------------------------------------------------------------------------------- |
| Nodes            | Minimal descriptors: `{ id, kind, parent, decls, labelledEdges }`                                                   |
| Roots            | Entry-point nodes (from `mkRoots` or hand-written)                                                                  |
| Children         | The nodes the `children` attribute SELECTS from the scope's own node set — a selection, never a mint                |
| Derived Children | Nodes GROWN by `derived-children`, declared as a `spawns` entry on the host kind (builder reads `self.node` only)   |
| Attributes       | Computed values on nodes — demand-driven, memoized via `_eval`                                                      |
| Combinators      | Attribute constructors: `inherit'`, `inheritAll`, `inheritSet`, `circular`, `collectionAttr`; resolution: `resolve` |
| Tier 1           | Navigation: `self.node id`, `self.get id attrName` — O(1) or O(depth)                                               |
| Tier 2           | Materialization: `self.allNodes` — O(n), forces full tree                                                           |

## Example

A hierarchical configuration: environments contain hosts, hosts inherit environment config.

```nix
let
  engine = import ./gen-scope { };   # nixpkgs-lib-free; `lib` below is the consumer's own

  roots = engine.mkRoots {
    parentGraph = engine.graph.overlay
      (engine.graph.star "env:prod" [ "host:web" "host:db" ])
      (engine.graph.star "env:dev" [ "host:dev" ]);
    decls = {
      "env:prod" = { region = "us-east"; isHighSec = true; };
      "env:dev"  = { region = "eu-west"; isHighSec = false; };
      "host:web" = { role = "frontend"; };
      "host:db"  = { role = "database"; };
      "host:dev" = { role = "all"; };
    };
  };

  # `eval opts attributes scope`: the options first, then the grammar, then the scope it runs over.
  result = engine.eval { } {
    # Tree stays flat — nothing is contained in anything here
    children = _self: _id: {};

    # The boundary-mark floor every resolution reads; `[ ]` states none.
    marks = _self: _id: [ ];

    # Inherited: walks parent chain
    region = engine.inherit' { } (n: n.decls.region or null);

    # Synthesized: computed from node data
    greeting = self: id:
      "hello ${id} in ${self.get id "region"}";
  } roots;
in {
  webRegion = result.get "host:web" "region";     # "us-east"
  webGreeting = result.get "host:web" "greeting"; # "hello host:web in us-east"
  devRegion = result.get "host:dev" "region";     # "eu-west"
}
```

## HOAG: Dynamic Tree Expansion

**There is ONE growth channel, and `children` is not it.** `children` SELECTS among the nodes the scope already carries; a record under a key the scope does not carry is refused by name. Everything that grows the node set is declared as a `spawns` entry on the kind it expands from, which is what makes the descent guarantee below cover *all* growth by construction rather than one channel of two.

```nix
children = _self: id: lib.filterAttrs (_: n: n.parent == id) scope.nodes;
```

That is the whole of the selection shape, and it is what every shipped example writes. It moves nothing through the kind order, because it introduces no node to rank — so **same-kind containment stays expressible**: a directory containing a directory is an ordinary selection, not an expansion that has to descend.

A body that returns a record the scope does not carry is refused, naming the host, the offending keys, and the remedy:

```
gen-scope: node 'env:prod' declares child(ren) ["host:web-1@env:prod"] that the scope
does not carry. `children` SELECTS among the nodes the scope already registered — it is
not a growth channel …
```

### `derived-children` — Second-Stage Synthesis, DECLARED ON THE KIND IT EXPANDS FROM

`derived-children` is the ONLY attribute that grows the node set. Its builder is handed the **spawn handle**, which serves one name, `node` — a node's `{ id; parent; decls; kind; labelledEdges; }`, with `labelledEdges = { }` for a node that carries none — and never an evaluated attribute: a spawn declares what nodes exist, not what they are worth, so a growth decision reads declarations. A spawn predicated on an evaluated attribute belongs on the `nta` channel, whose builder reads through the ordinary accessor. It is **not written as an attribute**: an expansion is declared on the kind it expands from, and writing the name directly is refused.

```nix
kinds = mkKinds [
  (mkKind { } "admin-user")
  (mkKind {
    below = [ "admin-user" ];                # the ORDER is what licenses the expansion
    spawns.admins = {                        # the KEY is the edge's label, answered by `containedAs`
      produced = "admin-user";               # the produced kind, which must be in `below`
      builder = self: id:
        let host = (self.node id).decls; in  # the spawn handle serves `node`, never `get`
        if builtins.elem "alice" (host.sudoers or [ ])
        then { "user:alice-admin@${id}" = { decls.user = "alice"; }; }   # `id`, `kind`, `parent` are stamped
        else { };
    };
  } "host")
];
roots = mkRoots {
  inherit kinds;
  parentGraph = graph.node "h";
  kindById.h = "host";
  decls.h.sudoers = [ "alice" ];
};
```

**Why the declaration is not where the builder used to be.** A bare `derived-children` returned records carrying whatever `kind` string their author wrote, so a spawn minted a fresh kind per level as freely as it minted a fresh id — an expansion that descended nothing was indistinguishable from one that did, and neither growth was observable from anywhere. Söderberg & Hedin §7 (printed 320) states the conservative termination technique as *"ordering the nonterminals (the node types), so that each new NTA has a lower order than its host"*, and in Vogt's formalism an expansion produces a symbol the **grammar declares** — the produced symbol is never a runtime choice. Both put the expansion on the node type.

So:

- **The produced kind must be `below` the host's**, refused at `mkKind` where the declaration is built. A non-descending expansion is **inexpressible**, not detected: `mkKinds` mints each kind against the kinds declared before it, so every resolved `below` edge strictly decreases `depth`, and nothing at evaluation time compares two ranks.
- **The substrate stamps `kind`** from the entry's `produced`, `parent` from the host, and `id` from the key the builder returned the child under, and stamps the produced kind's **record** beside them: the record the host's kind resolved under that kind's name when it was minted. The evaluator follows that record, never a lookup of `kind` in the registry, so no registry value — a `//` merge of two registries included — can re-route a spawn chain. The entry's label rides the same stamp under an internal field, read only by the query `containedAs`.
  A builder returning a record that carries its own `kind` is refused by name — that field is the only way a firing-time kind choice could still be attempted. A `parent` other than the host, a label of its own (`containedAs`, or the internal `_containedAs`), or an `id` other than the child's key, is refused by name too: the key is the identity, and a second copy that disagrees names a node nothing registered.
- **A host's entries compose in `below` order of their `produced`, then by label** (bytewise) within one kind, the only order an attribute set carries.
- **A node of no kind spawns nothing**, and that is the honest reading rather than a hole: an expansion descends a rank, and a node outside the kind vocabulary has none.
- **A spawned key names a child in the whole scope.** Two hosts claiming one key make a lookup by that key ambiguous, even when the records agree. Give each child a key such as `"backup@${id}"` and pass the exported `parseParent`. For a single shared node, register it once and select it through `children`.
  - A root, an identifier minted by `nta`, or a child placed by `parseParent` has a direct route. A lookup through a named parent reads that host. A subtree uses the records it holds. A parent that did not spawn the requested key cannot supply it. When a parser assigns a child to a different host that also owns the key, reading the first host’s children exposes the collision.
  - **Names come before unplaced reads.** While a builder declares its children, a read of a spawned child without a known parent throws. If the builder catches the error, the names it returns are its declaration. A later read of a field of the child can still use the finished lookup. Place any child needed to decide names with `parseParent`.
  - An unplaced lookup or a full listing requires a complete, unambiguous set of names across ordinary spawn builders. An unrelated collision matters because a caught error can change another child's value. Validation gives builders the recorded origins, reading a requested record there with the ordinary checks. A failed declaration, two claimants or a changed name set stops the query. Validation never adds a name. Records stay lazy unless a builder itself needs them to compute names. The listing uses the producer’s actual order.
  - **Limits.** A lookup can miss a second claim under an `nta`-grown host. A listing that reaches both still refuses. An address minted by `nta` still identifies its record directly. If a builder computes a name from that record, a seed that reads a spawned child must obey the same placement rule. Place the child the seed reads. A catch handler must test `success` before treating the result of `tryEval` as a string. A cycle in which each builder asks whether the other child is absent may enter evaluator recursion during validation. Nix cannot catch every failure, including `abort`, a missing attribute or a type error. Neither this check nor a parent parser proves termination of arbitrary builder code.
- **A builder states its children's order by returning a list.** A builder (or a `children` body) returns either a list of `{ name; value; }` — `builtins.listToAttrs`' own input shape — whose order is the list's, or an attribute set keyed by child id, whose order is its names'. The key is the child's identity either way, so a list naming one child twice is refused by name, as is an entry that is not a `{ name; value; }` pair and a value that is neither shape. `get id "derived-children"` still answers the identity-keyed map; the order is read through `childrenIds`, `siblings`, `descendants`, `collectionAttr` and `allNodeIds`.

**And there is no second channel to close.** `children` used to grow the node set through the same walk, so a body could mint a node whose kind it chose and the descent guarantee held on one channel of two. That half is closed: `children` selects among registered nodes and a record under an unregistered key is refused by name. The two things the attribute used to do are SEPARATED rather than ordered — requiring descent of `children` itself was the arm that could not be taken, because static containment is same-kind by nature (a `dir` contains a `dir`) and a self-loop in `below` is refused at registration, so nested directories would have become inexpressible. Selection introduces no node to rank; growth leaves through the channel where the produced kind is the declaration's. **⇒ The descent guarantee covers all growth, by construction, with no second check.**

## API Reference

### `eval`

```nix
eval {
  parseParent ? null;  # id → parentId | null
  prior ? null;        # a prior EVALUATION's accessor — not a result map
  decision ? coldDecision;  # { isClean; reusable; } — see `evalWarm`
  declaredDependencies ? null;  # `gen-graph.mkDeclaredEdges`'s value; null = none supplied
  provenance ? [ ];    # plain data carried back to the caller on the result
} attributes scope     # attributes: { attrName = self: id: value; }; scope: `mkRoots`' record
```

Returns `{ node, get, getNta, ntaCursor, getHostAt, allNodes, allNodeIds, allNodesWhere, subtreeOf, nodesOfKind, facade, resolutional, served, structuralAttributes, structuralEdges, projectionFindings, decisionFindings, provenance }`:

| Function                         | Cost                      | Description                                                                                                                                                                                                                                                                                                                                                                                             |
| -------------------------------- | ------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `result.node id`                 | O(1) root, O(depth) synth | Resolve node structural data                                                                                                                                                                                                                                                                                                                                                                            |
| `result.get id attrName`         | O(1) amortized            | Demand-driven attribute access (memoized)                                                                                                                                                                                                                                                                                                                                                               |
| `result.allNodes`                | O(n)                      | Tier 2: flat map of all reachable nodes                                                                                                                                                                                                                                                                                                                                                                 |
| `result.allNodeIds`              | O(n)                      | Tier 2: the same node set as an **ordered** id list — see [Materialization order](#materialization-order)                                                                                                                                                                                                                                                                                               |
| `result.allNodesWhere pred`      | O(n)                      | Tier 2: selective materialization filtered by predicate on node data                                                                                                                                                                                                                                                                                                                                    |
| `result.subtreeOf rootId`        | O(subtree)                | Tier 2: materialize only the subtree rooted at a given node                                                                                                                                                                                                                                                                                                                                             |
| `result.nodesOfKind type`        | O(n)                      | Tier 2: all nodes matching a given type string                                                                                                                                                                                                                                                                                                                                                          |
| `result.facade`                  | O(1)                      | The restricted read record an incremental plane is handed — see [`evalWarm`](#evalwarm)                                                                                                                                                                                                                                                                                                                 |
| `result.resolutional id`         | O(a)                      | The reuse vocabulary at a node: this attribute set minus the structural partition                                                                                                                                                                                                                                                                                                                       |
| `result.served id`               | O(a·r)                    | What the decision asked to reuse, intersected with that vocabulary                                                                                                                                                                                                                                                                                                                                      |
| `result.structuralAttributes id` | O(1) + per entry          | The structural partition of the node's attribute set, as a record `name -> value`, readable without forcing any resolutional attribute. Its key set is the structural partition taken over the consumer's own attribute set, so a name entering the partition enters this record                                                                                                                        |
| `result.structuralEdges id`      | O(n) — forces the walk    | The **same partition as a relation**, `id -> [id]`: the endpoint set of the node's structural attributes, deduplicated. Child-bearing attributes contribute their **keys**, every other structural attribute contributes **itself**. Forces no resolutional attribute, and forces no child's record — but it does force `allNodeIds`, because the codomain check below is a claim about the whole graph |
| `result.projectionFindings id`   | O(a), only if forced      | Debug-mode validator for that relation: every non-child-bearing structural attribute of this node whose value is not a list of node ids, as a message; `[ ]` when clean                                                                                                                                                                                                                                 |
| `result.decisionFindings`        | O(n·r), only if forced    | Debug-mode validator: every attribute a decision named that the node's vocabulary does not contain                                                                                                                                                                                                                                                                                                      |
| `result.provenance`              | O(1)                      | The provenance the caller supplied, carried back on the result rather than dropped                                                                                                                                                                                                                                                                                                                      |

**Special attributes:** `children` and `derived-children` are auto-wrapped — a node's `_eval` holds each as the channel's record `{ nodes; nodeOrder; }`, whose `nodes` gives every child a co-located `_eval` cache. `get` publishes `nodes`, the identity-keyed map; the production order leaves through the query surface (`childrenIds`, `allNodeIds`).

**A host reads its own `nta` children through `getNta`.** In an evaluation whose kinds declare an `nta`, a body's reader carries `self.getNta name group key attrName`: the attribute of the reading node's own `nta` child, reached through the node's own product and the child's record. It never mints, decodes or resolves an identifier, and the child's own bodies read the child through the same record, so a read by identifier and a read through `getNta` reach one memo cell (one evaluation per node). An absent NTA, group or key is refused by name, and an unknown or quotient attribute with `getNta`'s own door-named refusal. The evaluation's record and any reader of an evaluation running no `nta` channel are bound to no node, and refuse by name. `evalDebug`'s reader carries it too, and applies the attribute on the record `getNta` resolved, so the read lands in the trace.

**Reading a group by path.** A node body can keep a shared prefix while reading several groups. For a family named `nested`, the two expressions below read the same child's attribute.

```nix
self.ntaCursor "nested" "host" "tools" "editor" null key attrName
self.getNta "nested" (builtins.toJSON [ "host" "tools" "editor" ]) key attrName
```

Each string step returns a function. Bind `tools = self.ntaCursor "nested" "host" "tools"` once and use `tools "editor" null key attrName` or `tools "shell" null key attrName`. An empty string is a step. Only `null` ends the path, so an immediate `null` asks `getNta` for `"[]"`. A plain family can supply that name. The JSON-path index reserves its root for `freeform` and refuses `"[]"` as a missing group, even if a producer put that name at the root. A single empty string instead addresses `[""]`. A step of any other type refuses. For names outside this JSON path convention, use `getNta` directly. Its arguments and errors are unchanged.

The library's `scope.ntaCursor self` selects this same operation. Scope owns the traversal and exposes neither the child product nor its layout. On an armed reader, the terminal read goes through the same declared-edge checks as `getNta`. Debug readers also use the by-name path. Only unarmed reads in a closed round can use the indexed fast path, and only when the terminal name matches the requested path. A miss takes the ordinary named lookup. Reading a prefix does not enumerate siblings.

**A group may be a candidate group.** A builder answers a group either as an attribute set of seeds, as before, or as `mkCandidates { members; incomplete; }`: the same seeds, with a statement of whether they are all the group's children. A complete candidate group reads as a closed one. An incomplete one answers its members by key, and refuses by name, with its stated reason, a read of any other key and any enumeration that reaches it, because listing only the members would silently omit children the builder knows exist and cannot represent. gen-merge uses it for the nested trees a foreign merge folds.

**A kind may declare an `nta` family ON DEMAND** (`mkKind { nta.<name> = …; ntaOnDemand = [ "<name>" ]; }`). Its children are nodes like any other `nta` child — minted from the host's coordinates, stamped with its kind, one memo cell each — and `getNta` and a read by identifier reach them at any depth. No enumerating read does: `allNodes`, `allNodeIds`, `subtreeOf`, `nodesOfKind`, `allNodesWhere`, the facade, the composed child records, and `structuralAttributes` with the edge relation and findings read off it, all read the product through one binding, `ntaEnumerated`, which drops the host kind's on-demand families. That is what lets a kind declare a family that grows without end, one child per node at every level, as a lazy regress: the enumerated node set stays finite because it never descends one, and a demand descends exactly as far as it reads. A demand that never ends diverges into Nix's call-depth abort, uncatchable — the price this channel already records for non-well-founded lazy data. Naming a family the kind's `nta` does not declare, naming one twice, or giving a non-list, is refused by name at `mkKind`: `ntaOnDemand` is a set written as a list, so a repeat is refused rather than dropped, and two kinds whose families differ only in order are one kind at the registry door. An evaluation whose kinds declare no on-demand family pays one test, once. One read is not served on such a child: a `circular` attribute. A shared round's universe is derived from the enumerated node set, which holds no on-demand child, so a circular attribute demanded on one is refused by name ("… is not in the round's universe …"); declare circular equations on nodes the enumeration holds. Children built on demand are not listed, so `collectionAttr`'s `"children"` gather does not gather them, and nothing reports it.

**An `nta` child reads its host's equation at its own coordinates through `getHostAt`.** On an `nta` child's reader with no circular round open, `self.getHostAt attrName` answers `(the host's attrName).${ntaName}.${group}.${key}` — the inherited attribute the host defines for that child (Söderberg & Hedin 2013 §2.3, §4.1). The coordinates are the ones the host's product is wrapped at, so nothing is minted or decoded, and a read by identifier reaches the same reader. The host attribute is read through the host's own accessor, so it is one memo cell however many children read it. Four refusals, by name, in both evaluators: every other reader (the evaluation's record, a root's or a `children` child's reader, a child's body applied while a round is open, any reader of an evaluation running no `nta` channel, and in `evalDebug` the reader of an id that is not an `nta` child's); an unknown attribute; a quotient attribute; and a host attribute carrying no entry at the child's coordinates.

**An armed body's reader is closed.** Given a declared relation (`foldEquations`, or `eval` / `evalWarm` with `declaredDependencies`), the reader a body is handed carries exactly nine readable names: the guarded demand forms `node`, `get`, `getRepresentative`, `getNta`, `ntaCursor`, `getHostAt` and `_childOrder`, each refusing by name a target its node did not declare (an `nta` child and its host are nodes like any other, so `getNta` and `getHostAt` read across a declared edge), the one enumeration `allNodeIds`, which answers the node set's ids with no edge consulted, and the armed-reader marker `reader`, the constant `true`, which takes no target and guards nothing. An unarmed reader never carries `reader`, so `self ? reader` is the portable test for an armed one (reading `self.reader` on an unarmed reader aborts as a missing attribute). Each of the fifteen other fields the substrate accessor carries (`_childSet`, `_childRecords`, `_walkFrom`, `subtreeOf`, `allNodes`, `allNodesWhere`, `nodesOfKind`, `facade`, and the evaluation record's `structuralAttributes`, `structuralEdges`, `projectionFindings`, `decisionFindings`, `resolutional`, `served` and `provenance`) is a named refusal, catchable, whose text names the capability and the supported repair (`seamAcquisitionDefect` with `target = null` and `through = "<field>"` returns it). A field the substrate gains later is absent from the reader, so it aborts as a missing attribute rather than serving. The records a body receives are the records as authored: `node`, and `get`, `getNta` and `getHostAt` on a child-bearing attribute, hand back the record a child's wrapper was built from, never the wrapper's co-located `_eval` cache. The published `children` and `nodesByKind` read through the guarded names on an armed reader, so they answer a fully declared read and refuse an undeclared one; unarmed, they are unchanged. Not closed, and stated: `allNodeIds` serves a change of membership to a warm pass unguarded, a field read off a record a body obtained lawfully is not an acquisition, and a node map a body closes over lexically crosses no seam.

**The structural codomain contract.** `structuralEdges` refuses, **by name**, a structural attribute
outside the two child-bearing families whose value is not a list of ids each naming a node of the
evaluated graph. The child-bearing families are not re-checked: `children` selects among registered
nodes and is refused otherwise, and `derived-children` keys become nodes by being descended, so a
check there asks a question already answered. Every other structural attribute is **your** equation,
and only a contract can close it.

The membership authority is `allNodeIds` — the **evaluated** node set, not the registration set — so
an endpoint naming a node the spawn channel produced is admitted. Refusals name the reading node and
the attribute; only the membership refusal names the offending id, because a shape refusal has no id
to name. `projectionFindings` returns those same messages instead of throwing, which is what an
assertion should read: a caught throw proves something refused, never that it refused for the reason
under test.

`structuralEdges` is an `eval` surface only. `evalDebug` binds `allNodeIds` to a refusal, so there is
no authority for the check to consult there.

#### Materialization order

`allNodes` is an attrset, and an attrset is a set: `builtins.attrNames` on it answers in bytewise codepoint order, and the order the walk found the nodes in is not recoverable from that value. `allNodeIds` is the same node set with that order kept:

- **root order, then pre-order depth-first** through `children` / `derived-children`, so a subtree is contiguous and a parent precedes its descendants;
- **roots in declaration order, siblings in production order.** Roots follow `scope.nodeOrder`, the declaration-ordered vertex list `mkRoots` returns beside the node set (`lib/graph.nix` carries vertices as a *list*, where `overlay` and `connect` concatenate). A node's children follow the order their producer wrote: a spawn builder or a `children` body that returns a list of `{ name; value; }` answers in list order, and one that returns an attribute set answers in its names' bytewise codepoint order (`attrNames { z; A; a; _b; "1"; }` is `[ "1" "A" "_b" "a" "z" ]`, uppercase before underscore before lowercase);
- **a node's producers compose in blocks:** the `children` half (selected nodes), then each spawn entry, in the host kind's `below` order of its `produced` and by label within one kind, then the enumerated `nta` children. Measured on a root `r` selecting `b`, `z` and spawning `aa`: `childrenIds ev "r"` is `[ "b" "z" "aa" ]`, where interleaving by id would read `[ "aa" "b" "z" ]`. `below` is the kind's declared, ordered list of what it produces, so a kind may appear in it once (`mkKind` refuses a repeat by name). Placing `nta` last is a stated convention: `nta` adds no `below` entry, so `below` cannot place it;
- **repeats dropped first-occurrence-wins**, the same rule `listToAttrs` applies to `allNodes`, so `sort lessThan result.allNodeIds == attrNames result.allNodes`. A node reached both as a root and as another root's child is the ordinary case, so the walk avoids re-expanding already-visited registered vertices;
- **traversable `children` cycles terminate first-occurrence-wins** (matching `descendants`), while a structural `parent` cycle remains refused by name at `resolve` (D9);
- **fault selection is unspecified when a tree carries two separate faults:** any single fault raises its own refusal, while a tree with two independent faults (for example, a selected root and a spawned child whose `children` bodies both throw) still refuses and may report either fault.

This is the survey order a gather or a reverse reference attribute is defined over: contributions combine in a traversal order of the tree, not in a codepoint order of node names. `resolve`'s converse (`direction = "inbound"`) enumerates a node's sources in it for exactly that reason. ★ **The order rule is this library's, claimed from no text.** It was once cited to "Hedin & Magnusson 2003; Sloane 2010 §7", and neither primary carries it: *contribution* and *traversal order* each occur **0** times in Hedin & Magnusson (against *aspect* 80, *attribute* 93 in the same run), and Sloane §7 is *Conclusion and Future Work*, whose only sentence on the subject is "we are adding collection attributes". The argument for the order is given where it is used, at [the converse](#resolve--the-one-resolution-calculus), and stands on the duality alone.

### `evalDebug`

Same interface as `eval`. Provides structured cycle traces instead of Nix's opaque "infinite recursion." Trade-off: defeats memoization. Use for diagnosing cycles only.

The trace is a **returned value**, not text inside an error. Alongside `node` and `get`, the accessor carries:

| Function                  | Description                                                                                                                                           |
| ------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------- |
| `d.trace`                 | The read path this accessor was reached along                                                                                                         |
| `d.getTraced id attrName` | `{ value; trace; }` — the path is readable **without forcing the value**, so it survives the cycle and unknown-attribute cases where the value throws |

`get` is `getTraced` with the path dropped (on a quotient carrier `getRepresentative` is, and `get` refuses), so the two cannot drift apart. What is recorded is the **path** from the root read to this one; the union of reads across sibling branches is not recoverable, because the thread runs downward into the consumer's attribute functions and their results are values.

### `evalWarm`

```nix
evalWarm {
  parseParent ? null;  # id → parentId | null
  provenance ? [ ];
  declaredDependencies ? null;  # gen-graph.mkDeclaredEdges' relation, as `eval` takes it
} {
  scope;               # `mkRoots`' record
  attributes;          # { attrName = self: id: value; }
  prior;               # a prior EVALUATION's accessor
  decision;            # mkDecision { isClean; reusable; }
}
```

Reuse-driven variant of `eval`. Both plane arguments are **mandatory**: an evaluation that means to reuse says which prior it reuses from and which decision authorises it, rather than inheriting a default that decides for it. Returns the same shape as `eval`.

**`declaredDependencies` arms the warm pass as it arms `eval`.** A node the decision does not call clean is recomputed through the reader the relation guards, so a warm evaluation refuses every undeclared read the cold fold refuses, through any of the closed reader's guarded names (below). `null`, the default, is `eval`'s third state: no contract, nothing refused. Any other value must be `gen-graph.mkDeclaredEdges`' relation, and is refused naming `gen-scope.evalWarm` otherwise.

**The interface is a DECISION interface.** The plane takes the current program, a prior evaluation and the graph, and returns a `Decision` — a predicate over nodes and a projection over the prior evaluation's results. The evaluator consumes it and does all recomputation. A `Decision` is two total functions and carries **no values**, so a plane that accumulates its own evaluation state has nowhere to put a result; `mkDecision` is a record door, so a missing field is refused by name, catchably, and a field holding values is admitted and never read: the `Decision` carries its two functions and nothing else.

**The prior is an accessor, not a result map.** Reuse is intra-evaluation: the prior is another evaluation live inside the same one, so there is nothing to materialize and nothing persists from one invocation to the next.

**Structure is never reused.** `children`, `derived-children`, every `edges-*` label, the relations the resolver traverses (`imports`) and `includes` are decided by one syntactic predicate (`structural`) and always recomputed — the branch that does so fires before the decision is consulted at all, so a decision naming a structural attribute is inconsequential rather than dangerous. A dirty descendant therefore stays reachable through freshly-materialized parents, and a labelled reachability relation is never read stale. The cost is real and taken deliberately: a reuse-driven evaluation pays edge-set recomputation.

**What the plane is handed** is `result.facade` — exactly `{ get; nodeIds; resolutional; }`, and that **key set is closed and checkable**: no `node` entry, no materialization surfaces, no combinator entries, and a read outside those three names is an attribute that does not exist rather than one that is refused.

**What that does *not* close, stated because it would otherwise read as containment.** Closing the key set bounds the names the plane can ask this record for; it does not bound what is reachable through the values `get` returns. Two channels, both measured:

- `get id "children"` answers **node records**, each carrying `id` / `kind` / `parent` / `decls` and the co-located `_eval` cache — so `(get id "children").<kid>._eval.<attr>` evaluates without passing through `get`, and `decls` / `parent` are read straight off the record. Raw node records are **reachable**.
  Validation is the library's, on the reads it interprets: `mkRoots` (an entry's `decls`, and the formal itself), the spawn handle, the fold accessor's `nodeData` and `subtypeOf` each refuse a non-set `decls` by name. Reading a record back — `ev.node id`, `self.node id`, `allNodes`, or the records a `children` body returns — is not validation: a hand-built record is returned as built, and its `decls` is the caller's own data.
- `get` accepts **any string**. Withholding the combinators withholds the combinators; it does not stop a caller building `"edges-" + label` and passing it in.

This is the same shape as the fact that there is no single read choke point anywhere in this library, and the facade cells pin it as measured fact rather than arguing it away. So the facade bounds one consumer's **entry points**; it does not make gen-scope single-choke-point, because the evaluator's own attribute functions keep every read channel they have. What survives the residual is the property reuse actually rests on: **no structural value is ever served from a prior evaluation**, which is a property of the evaluator's branch order and not of this record.

Under `coldDecision` — nothing clean, nothing reusable — the reuse branch never fires, so `eval` and cold-decision `evalWarm` are byte-identical; they share a single code path.

```nix
prior = engine.eval { } attributes roots;   # the previous evaluation
result = engine.evalWarm { } {
  scope = roots;
  inherit attributes prior;
  decision = engine.mkDecision {
    isClean = id: id != "host:db";      # only db changed
    reusable = _: [ "region" ];         # and this is what may be reused
  };
};
result.get "host:web" "region"   # reused from `prior`, compute fn not forced
result.get "host:db"  "region"   # recomputed (db is dirty)
```

### The structural partition

```nix
structural name          # → bool, total on every string
resolutionalNames names  # → the complement over a list of names
edgePrefix               # "edges-" — the reserved structural namespace
```

An attribute is **structural** when the graph's shape depends on it: `children`, `derived-children`, anything under `edges-`, the relations the resolver traverses (`imports`), `includes`, and the boundary-mark floor `marks`. `marks` is structural but is not an edge relation — its codomain is a list of marks, not of node ids — so the endpoint projection (`structuralEdges`, `projectionFindings`) reads every structural name but `marks`. The predicate is over the **name** rather than an enumeration because `edges-<label>` is an open family whose members are built during evaluation, so no list could be complete — and an under-inclusive partition would admit a structural name into the reuse vocabulary, where reusing it serves a stale edge relation.

**The relation names are one binding, not two literals.** `imports` is reached by the resolver under a name and reserved by the classifier under the same one, so both read `lib/traversal-names.nix` and neither writes the string down. Two agreeing literals would be a coincidence, and the failure when they stopped agreeing would be silent: a traversed-but-unreserved relation is served from a warm prior, and the evaluation completes over a stale import relation with a well-typed value and no symptom. The predicate reserves that binding's **values** rather than restating a member, so a relation added there is reserved without a second edit. What it does not do is make the vocabulary complete — a traversal writing its own literal instead of taking a member still escapes, which is the residual below.

**And so is the edge namespace.** `edges-` is bound once in the classifier that owns it and published as `edgePrefix`; the calculus's `targetsAt` (`lib/calculus.nix`) reads that binding where it builds an edge attribute name — the one place any edge name is built, since every edge read, `followEdge` and `collectionAttr`'s `label:` traversal included, is a resolution — rather than re-spelling the string. The label is keyed by its text there, so a label carrying store-path context answers rather than aborting; `followEdge` and the `label:` traversal refuse a label that is not a string naming the letter. A second spelling admits the same silent failure: a name built under a prefix the partition does not reserve classifies resolutional and is served from a prior, so the evaluation answers over a stale edge set with a well-typed value and no symptom. The residual above applies here unchanged — a **caller** assembling `"edges-" + label` itself is outside any predicate over attribute names.

**Its stated domain.** The predicate is decidable and total, but its faithfulness rests on consumers naming structural attributes inside the reserved namespace. An attribute that is structural in *meaning* under a name outside it — `myEdges` — classifies resolutional and may be reused. Semantic structurality is undecidable, so that residual is real and is not closed here; what catches it is the byte-parity oracle, since a stale structural value is a parity failure.

Containment needs no term: a node's parent rides the node record's `.parent` field and never reaches the evaluator as an attribute name.

### Read sets: derived, never declared

There is **no read-set construct in this library**, and its absence is the design rather than a gap. A read set declared beside a rule does not simplify away — it never exists, because **the body IS the read set** (Van Gelder 1991 Def 3.3 and §8; Sagiv 1990 printed 664; Vogt 1989 Def 3.5 p. 139). Reads derive from the graph's declared dependency relation.

An incremental consumer that needs an explicit dependency relation reads it off `foldEquations`' seal:

```nix
ctx.accessor.dependencies id   # → [id]   the declared relation itself
ctx.trace.<id>.deps            # → [id]   the same list, indexed per node
```

`trace.<id>.deps` is derived as `accessor.dependencies id` at seal time, so the two agree by construction rather than by upkeep. Both are pure and memo-free — neither runs through `get`.

`accessor.trace id` is the guarded form of the same per-node lookup: `trace.<id>` selection on a **missing** id is the interpreter's own `attribute missing` abort — uncatchable by `tryEval`, naming neither the id nor the relation — so the accessor carries a lookup that refuses by name (`gen-scope: no trace for node '<id>' — node not reachable from roots`), beside `accessor.dependencies`, whose missing-id read already refuses in the same family. A present id answers the sealed entry itself, and `trace.<id> or default` remains the caller-side opt-out.

The *dynamic* read-set (the attributes a node actually `self.get`s) is only recoverable via `evalDebug`'s fresh-`self`-per-`get` — `getTraced` returns that recording as a value — and that construction defeats memoization; there is no pure, memo-preserving way to capture it, so the declared relation is the inspectable contract, and a validator over the dynamic recording is what shows whether it covers the reads.

### `mkRoots`

```nix
mkRoots {
  parentGraph ? empty;   # Algebraic graph for P edges (child → parent)
  importGraph ? empty;   # Algebraic graph for I edges
  edgeGraphs ? [];       # Custom labeled edges: [ { label; graph; } ]; `P`, `I`, `imports` and `parent` are reserved
  decls ? {};            # { nodeId → attrset }
  kindById ? {};         # { nodeId → registered kind NAME }
  kinds ? null;          # the registry from `mkKinds` that `kindById` names into
  strict ? true;         # true: deepSeq validates parent uniqueness upfront
  containedAs ? {};      # { nodeId → label }: the root's containing registry, answered by `containedAs ev id`
}
```

A `decls` that is not an attribute set, or an entry of it that is not one, is refused by name where it is first read; nothing is checked before.

Returns `{ nodes; nodeOrder; kinds; }` — the node descriptors `{ id, kind, parent, decls, labelledEdges }` (`decls` exactly as the caller wrote it, `labelledEdges` the node's edge index, every declared label present), the declared vertex order, and the registry the kinds were validated against. Every evaluator entry takes that **whole record** as `scope`; `buildNodes` is a tombstone that refuses the old name, because a bare node map and this record are near-indistinguishable to a caller and catastrophically different to an enumerating read.

**Node kinds register, and both directions of the absence are refused.** `kind` used to be `kindById.${id} or null` and nothing else: a per-id free-form string with no registry behind it, so any spelling was a kind and the kind set grew as freely as the node set. A well-founded order over kinds cannot live on a set like that — an order needs a domain. So declaring `kindById` **with no `kinds` registry** is refused by name, and so is a spelling the registry does not carry. A caller declaring no types at all is unaffected and pays nothing: there is no kind to be unregistered, and the order over an empty vocabulary is trivially well founded. What such a caller cannot do is expand, because an expansion descends a rank and a node with no kind has none.

The registry travels **on** the returned record rather than as a second formal at `eval`, so the vocabulary a node's kind was validated against and the vocabulary its expansions are declared in are one value.

**Every containment edge carries its label, answered by the query `containedAs ev id`, and no published record field carries it.** Each channel's label is read where its producer records it: a root's is the label `mkRoots`' `containedAs` gives it (the registry containing it), and a spawned child's is its entry's label, each riding the record its producer builds under an internal field; an `nta` child's is its NTA name, the key its host's product files it under, read from that product. The channel is decided by **membership**, the decision `node` itself makes, never by an identifier's spelling: an id spelled like an `nta` identifier that the decoded host's product does not carry is answered as `node` answers it. A candidate group's member answers its NTA name wherever `node` serves it, an incomplete group's included. The query answers `null` for a root no label names and refuses a non-member as `node` refuses it. The evaluation is its only argument, so every label is the evaluation's own. A spawn builder asserting a label is refused by name. A scope declaring no root label keeps its root records field for field and pays nothing per node, and the scope carries no label map; a `containedAs` key naming no vertex, or a label that is not a string, is refused by name, and so is a `containedAs` that is not an attribute set.

**`imports` and `parent` are reserved beside them**: they are the calculus's letters for the same two relations (`resolve` reads `imports` from the import relation and `parent` from the node record, never from an `edges-` attribute), so a lifted label spelled like either would be held in the record's `labelledEdges` and walked by nothing. **`P` and `I` are reserved labels, and `edgeGraphs` is refused by name if it carries either.** They are this constructor's own names for the containment and import relations, whose edges arrive as `parentGraph` and `importGraph`. The caller's labels merge *last*, so a caller offering `P` or `I` would replace the argument it passed in the same call — and `P` is not an ordinary label in any case: the partial-function guard is stated of it by name (Neron 2015 §2.2) and the label index is built from every label except it. The refusal names the offending label and the argument that owns it. Every other label is the caller's, and the reservation does not depend on whether the corresponding argument was supplied.

Edge data is published on each node record as the field `labelledEdges`: `{ I = [...]; customLabel = [...]; }`, every target per label in declared order, with every declared label present. It sits beside `parent`, the containment relation's field, and shares no namespace with `decls`, which is returned exactly as the caller wrote it. The index is raw: no mark is applied to it, so it reports what was authored, while `followEdge` and the consumer's `edges-<label>` attributes are the visible traversal over it, which a boundary mark can withhold. A spawned or `nta` child carries no `labelledEdges` field, since it declares no edge graph: read it as `.labelledEdges.<label> or [ ]`, and the spawn handle serves `{ }` for it. Consumers define attributes to interpret these edges:

```nix
attributes = {
  imports = self: id: (self.node id).labelledEdges.I or [];
  children = self: id: {};
};
```

### Algebraic Graph Construction

Published under the one namespace `graph` (`scope.graph.node`, `scope.graph.edge`, …). Four core primitives (Mokhov, 2017 §2.1):

| Function        | Signature               | Description                                   |
| --------------- | ----------------------- | --------------------------------------------- |
| `graph.empty`   | `graph`                 | Empty graph                                   |
| `graph.node`    | `string → graph`        | Single node                                   |
| `graph.overlay` | `graph → graph → graph` | Union (commutative, associative, idempotent)  |
| `graph.connect` | `{ from, to } → graph`  | Overlay + cross-product edges, `from` to `to` |

Derived constructors (Mokhov, 2017 §2.2, §5.1):

| Function         | Description                                                      |
| ---------------- | ---------------------------------------------------------------- |
| `graph.overlays` | Fold overlay over list of graphs                                 |
| `graph.nodes`    | List of isolated nodes                                           |
| `graph.edge`     | Single edge `{ from; to; }` between two vertex IDs               |
| `graph.edges`    | List of `{ from, to }` records                                   |
| `graph.path`     | Sequential chain of edges                                        |
| `graph.circuit`  | Cycle connecting last to first                                   |
| `graph.star`     | Center vertex with leaf edges (inverted: leaves point to center) |
| `graph.clique`   | Fully connected subgraph                                         |
| `graph.tree`     | Recursive `{ root, children }` structure                         |
| `graph.forest`   | List of trees                                                    |

Graph transformations (Mokhov, 2017 §5.2-5.5):

| Function           | Description                    |
| ------------------ | ------------------------------ |
| `graph.gmap`       | Map function over vertices     |
| `graph.induce`     | Subgraph matching predicate    |
| `graph.transpose`  | Flip all edge directions       |
| `graph.hasNode`    | Node membership test           |
| `graph.hasEdge`    | Edge membership test           |
| `graph.removeNode` | Remove node and incident edges |
| `graph.removeEdge` | Remove a single edge           |

### `resolve` — the one resolution calculus

```nix
resolve { wf; dataFilter; mode ? "reachable"; order ?; group ?; groupBy ?; bound ?; direction ? "outbound"; } self from
# → { mode; answers; withheld; }                    — plus { shadowed; single; } in mode "visible"
```

van Antwerpen et al. 2018 ("Scopes as Types") Fig. 1, run over an **evaluated** scope. `wf` is label well-formedness (a regular expression over the alphabet, stepped by Brzozowski derivatives); `dataFilter` is `node → datum | null`, required and never defaulted; `order` is the label order `<l` over the alphabet and `$`, and must rank every letter of `wf`'s alphabet. The competition key is stated as exactly one of `group`, a declared constant (a string), and `groupBy`, a function `answer → string`; both together, or neither, is refused by name. `order` and the key are read only by mode `"visible"`, which requires both; given to another mode they are refused by name. (This `group` is the competition key of a resolution; it is unrelated to the `group` field of `mintNtaId { host; name; group; key; }`.)

| mode        | law                                                                                       | `answers`                                                                                                            |
| ----------- | ----------------------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------- |
| `reachable` | the WALK: a closure over ⟨node, derivative-state⟩, exact on cyclic graphs                 | `[ { node; value; } ]`, one per node, in first-reach order (below)                                                   |
| `witnesses` | the ACYCLIC PATH (NR-Cons): a path never re-enters a scope it visited, the start included | `[ { node; value; path; state; } ]`, one per path, depth-first; a diamond answers twice                              |
| `visible`   | `witnesses`, grouped by the key, each group's minimal set under `order`'s `<p`            | `[ { node; value; path; group; } ]`; `shadowed` holds the rest; `single group` is the one value or refuses AMBIGUITY |

**`reachable`'s order is first-reach.** The walk is breadth-first over ⟨node, state⟩, and each node answers once, at its first nullable visit. At each ⟨node, state⟩ the letters are taken in `wf`'s alphabet order, and a letter's edges in the attribute's declared order (outbound) or in `allNodeIds` order (inbound). The order therefore derives from declared inputs; it is not the codepoint order of the answer set, which would discard the walk that built it. Walking `e*` from `s` over `s —e→ z, b` and `z —e→ a` answers `[ s z b a ]`, where `witnesses` answers in depth-first pre-order `[ s z a b ]` and codepoint order would be `[ a b s z ]` (`calculus.test-ORDER-reachable-is-first-reach`). ★ The order rests on `builtins.genericClosure` processing its worklist first-in first-out and keeping the first item of each key. Nix implements that and does not document it.

**Why the derivative state set is finite (and what Brzozowski Thm 5.2 covers).** Brzozowski (1964) Theorem 5.2 proves finiteness of derivatives modulo the ACI identities of alternation alone (`R+R=R`, `P+Q=Q+P`, `(P+Q)+R=P+(Q+R)`). `lib/regex.nix` applies Owens, Reppy & Turon (2009) Def 4.1's enlarged smart-constructor normal form (adding right-nested sequence flattening, unit/zero absorption, and star collapse). Because this enlarged normal form does not commute with derivation, it can have *more* states than ACI alone — for `(_*a)*`, ACI reaches 3 states against 5 here (and `((a|b)*b)*` likewise has 3 against 5) — so Brzozowski's theorem alone does not cover it. Termination rests on a structural-induction proof over constructor-built terms (`lib/regex.nix`): every normal form `r` sits in a finite set `S(r)` closed under derivative *parts* into `⟨S(r)⟩` (all finite sums of subsets of `S(r)`), using the lemma that `prepend` is associative (`(a·u)·t = a·(u·t)` so the parts of `c·t` for a sequence `c` are the `e·t`), together with a fixed finite alphabet and no sha256 collision on state keys. The bound is a tower in star depth (termination only, not a cost budget), and walk termination over ⟨node, state⟩ also requires a finite node set.

**Resolution stays lazy in the data it shadows — under `group`**. Under a declared `group`, a nearer declaration shadows a farther one without forcing it: the nixpkgs mandatory-option idiom, `default = throw "you must set X"` on an ancestor overridden below, answers the override. Presence (`dataFilter`'s answer being non-null) is tested in shadowing order, one rank class at a time down the trie of step prefixes (each step a label and the scope it reaches, so two paths taking one label into different scopes part there and are never compared, van Antwerpen 2018 Fig. 1), and a candidate under a lower-ranked present one is never read. `groupBy` reads the datum by definition (a data order, van Antwerpen 2018 Fig. 1), so membership of a group is unknowable without it: under `groupBy` every witness's datum is forced, and that is the strict form, kept for keys that read data. A constant key belongs in `group`; `groupBy = _: "k"` is correct but strict. What each read forces under `group`:

| read                        | forces                                                                                                                                                                                                                 |
| --------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `single group`, `answers`   | the presence of every candidate in each rank class visited, up to the first non-empty one; never a candidate under a lower-ranked present one                                                                          |
| `shadowed`                  | the presence of every candidate: it lists the shadowed declarations, so presence is its content                                                                                                                        |
| `withheld`                  | no datum                                                                                                                                                                                                               |
| the walk (every read above) | `single` and `answers`: the edges, marks and `parent` field only of the scopes at the trie nodes the selection examines, so a shadowed scope's spine is never read; `shadowed` and `withheld`: every reachable scope's |
| under `groupBy`             | the presence of every witness, and whatever the key reads                                                                                                                                                              |

Presence forces the datum to weak head normal form only, and `dataFilter` is applied at most once per visit, whichever reads reach it (`./ci/bench/resolve-datafilter-calls.sh`). A datum that is present and itself throws is the answer, and throws when read. `single` under `group` refuses any other group name, which would otherwise answer `null` as if nothing were declared. A parent cycle is refused under `group` iff the `parent` fields the selection READ form one: the relation node → `parent` over every member of an examined trie node whose `parent` edge is admitted, which is exactly what the selection forced to examine the node. The verdict is a property of what was read, never of the label order it was read in or of the path that reached it, and a cycle above a shadowing declaration is not read, so not refused; `shadowed` and the other modes keep the whole-walk verdict. **The cost**: the staged selection is a loop over an explicit stack of trie nodes (`genericClosure`), so its stack depth does not grow with the walk's; a `parent*` read over a chain of one declaration at its root answers at depth 40,000 (the retired recursive `inherit'` aborted at 20,000; the strict key over the same walk answers at 4,800 and aborts at 6,400; host nix 2.34.8, default `max-call-depth`). Allocation is linear in the selection and superlinear only in the per-path seen set NR-Cons copies at each step, as the retired walk's was. A run of trie leaves in one rank class is decided in place and pushes no stack item: its members are read in kid order, each leaf's edges then, if its state accepts, its datum, so the first read to fail is the one a frame per leaf would meet first and the reported error is unchanged. `./ci/bench/resolve-visible-fanout.sh` holds the marginal cost per visit to an exact bound on a layered import DAG, on `neron` with imports fanning out of every chain scope, and on an `imports` chain with no leaf but its last, beside `./ci/bench/resolve-parent-chain.sh`'s exponent budget. A later change to `lazyParts` is checked by a trace differential, a fuzz harness kept with the design records outside this repository.

**The letters read the scope.** At each reached ⟨node, state⟩ the walk reads every letter whose derivative is not empty: `imports` reads the import relation, `parent` reads the node record's `.parent`, and any other letter `l` reads `edges-l`. A letter whose attribute the evaluation does not declare is refused by name, never read as no edges; declare it answering `[ ]`.

**The boundary marks are read in every resolution**. At the source of every edge the walk considers, `resolve` reads `marks` — `marks = self: id: [ { name; admits = label: bool; } … ]` — and admits an edge labelled `l` only if every mark admits `l`. `bound : id → [ mark ]` is the query's narrowing: its marks are added to the node's, so it can only remove edges. A withheld edge is reported by `withheld id → [ { label; target; marks; } ]`, naming every blocking mark. **An evaluation that declares no `marks` is refused by name**, at the door, from `from`, in every direction and mode, whether or not the walk then considers an edge; `marks = _: _: [ ];` is the declaration of none. Marks shape what a resolution or gather returns. They are not access control: whoever holds the evaluation can read any node by id.

**The converse** (`direction` is derivable: the query over the converse of the `L`-labelled edges, Mokhov 2017 §5.2). `direction = "inbound"` walks every letter backwards: from `id`, `imports` steps to each node that imports `id`, and `edges-l` to each node whose `edges-l` names `id`. A node does not know its sources locally, so an inbound read forces the full node set (Tier 2, like `collect`). **The marks are applied to the authored graph before the converse is taken**: the edge s —l→ id is admitted or withheld by the marks of `s`, its authored source, and `withheld s` reports it as authored. Inbound, `parent` steps to every node whose `.parent` is `id` — the scopes it contains — read from `.parent`, never from `children` (a separately declared selection channel); the converse of a partial function is a relation, not a containment, and a parent cycle the walk reads is refused by name (D9) as outbound. **An answer's `path` is in walk orientation**: each step `{ label; from; to; }` goes from the node the walk stood on to the next one, so under `inbound` `from` is the target of the authored edge and `to` its source. A path step is the walk's, not the authored edge; `withheld` is the one field in authored orientation. The sources are enumerated in [materialization order](#materialization-order) (`allNodeIds`), each once: the outbound walk's order is its traversal order, taken from each node's declared edge list, and the converse carries no declared list of its own, so the tree's traversal supplies it. The order rule is this library's own and is claimed from no paper — the citation its predecessor `queryReverse` carried, "Hedin & Magnusson 2003 inter-type declarations", names a term occurring **0** times there (*aspect* 80, *attribute* 93 in the same run), and Hedin (2000) carries no reverse direction either (*reverse*, *inverse*, *backward* 0 against *reference attribute* 47). Neither sorted nor deduplicated: a node on two acyclic reverse paths answers twice.

```nix
# Which nodes depend on "lib:core", directly or transitively?
map (a: a.value) (resolve {
  wf = wellFormed { alphabet = [ "imports" ]; expression = "imports imports*"; };
  dataFilter = n: n.id;
  mode = "witnesses";
  direction = "inbound";
} self "lib:core").answers
```

**The parameters are values.** `wellFormed { alphabet; expression; maxLength ? 1000; }` takes the expression as a string or as a term built by the published syntax `wfl.{ lit seq alt star opt plus any }`; every literal must be a letter of the alphabet. `labelOrder { alphabet; layers; endOfPath; }` ranks the letters, most specific first — two letters in one layer are incomparable — and `endOfPath` is `$`'s rank. The derivative engine itself is not published.

**`neron` is Néron et al. 2015's resolution** as a preset, `{ wf; order; }`: `parent* imports?` under `$ < imports < parent`, i.e. D < I < P. The single visible declaration a scope sees:

```nix
(resolve (neron // {
  mode = "visible";
  dataFilter = n: n.decls.x or null;
  group = "x";
}) self "child").single "x"
```

`transitiveImports = true` is `wf = wellFormed { alphabet = [ "parent" "imports" ]; expression = "parent* imports*"; }`, and an import that shadows the local declaration is `order = labelOrder { alphabet = [ "parent" "imports" ]; layers = [ [ "imports" ] [ ] [ "parent" ] ]; endOfPath = 1; }`.

### Attribute Combinators

#### `inherit'`

```nix
inherit' { } resolve self id
```

The first non-null `resolve node` up the parent chain, read by the calculus: `parent*` under mode `visible` with one rank (`$ < parent`, so the nearest declaration shadows every farther one) and `single`. It reads `marks` at every node it steps from, like every resolution, and a parent chain that returns to itself is refused by name where the walk meets it. **Its cost is linear in the chain**: no parent cycle is decided by a chain walk per `parent` read. From the leaf of a chain declared only at its root it measured 4,090 / 23,800 / 89,500 thunks at depth 10 / 100 / 400, the edge-letter control `up*` (visible, under the strict key) 3,229 / 15,109 / 54,709, and `neron`'s visible read 4,750 / 28,960 / 109,660 (host nix; `./ci/bench/resolve-parent-chain.sh`, which refuses a per-step exponent over 1.15 and holds the control to the same budget). It declares its one group (`group = "inherited"`), so an ancestor's datum, edges and `parent` field shadowed by a nearer declaration are never forced; it answers over a 40,000-deep chain (the `group` paragraph above). It takes no options; the recursion state it once took as `_visited` retired with the recursion.

#### `inheritAll`

```nix
inheritAll { combine ? null; } extract self id
```

Accumulates values along entire parent chain (ordered-list discipline — keeps duplicates, order-dependent).

`combine ? null` is that ordered-list discipline stated as a value rather than as a function. Nix compares no two functions, so a default spelled `a: b: a ++ b` could never be told apart from a caller passing that same expression, and the concatenation could never be recognised and taken in one pass; `null` is what makes it recognisable. The result is unchanged — a right fold of `++` over the chain's segments and their concatenation are the same list, order included. A supplied `combine` is folded RIGHT, `combine local (combine parent …)`, which is the association the walk has always had and which `test-inheritAll-supplied-combine-folds-right` pins.

**The chain is a resolution**: the calculus's `parent*` under mode `reachable`, whose first-reach order is nearest first on a chain, with `extract`'s value normalised to a list so every scope on the chain contributes a segment, an empty one `[ ]`. It therefore keeps the calculus's whole contract. A parent chain that returns to itself is refused by name (D9), where the hand walk it replaces answered by repeating its entry. A store-context id is keyed by its text. **A boundary mark withholds through it exactly as through `inherit'`, and silently**: a withheld edge ends the chain without a diagnostic, and the edge and the mark that withheld it are read from the same resolution's `withheld` ([`resolve`](#resolve--the-one-resolution-calculus)). Its cost is linear in the chain on both the list and the update axis — `ci/bench/resolve-folds.sh`. It takes no option but `combine`; the recursion state it once took as `_visited` retired with the recursion, and is refused by name.

#### `inheritSet`

```nix
inheritSet { eq ? a: b: a == b; } extract self id
```

Set-discipline sibling of `inheritAll`: a node's value = its own contribution ∪ every ancestor's, walking up the P-edge parent chain, **deduplicated** (`eq`, default `==`). Idempotent union — membership is the semantics, order/multiplicity carry none — so a value several ancestors contribute appears once and the set stays bounded along a deep chain. Use for an inherited control-fact set (e.g. suppressed-policy names) that a consumer tests by membership; use `inheritAll` when order and duplicates matter. Delegates the parent walk to `inheritAll`, so it reads the same marks, withholds as silently, and refuses the same parent cycle. Under the omitted default `==`, equal strings absorb every later twin's store-path string context onto the kept first occurrence (ADR-0034's strings-only kept-value rule, matching `combines.setUnion`) — so the kept string may carry a store-path context absorbed from a later twin and be refused as an attribute name or in `builtins.toFile`, as when a contextual string appeared first — while non-strings keep first-occurrence `==` dedup without walking arbitrary values (the stated non-string boundary); an explicitly passed `eq` runs verbatim with no context attached across custom-equality strings.

#### `circular`

```nix
circular { carrier = { bottom; leq; height; quotient; }; } f
# ⇒ { kind = "circular"; carrier = { … }; step = f; } — the DECLARATION the evaluator reads
```

Fixed-point iteration over a **declared carrier**, from its bottom value; the fixed point is the least one where the step is monotone. The combinator **declares**; the ascent runs at the evaluator, which reads the kind-tagged record at demand time — JastAdd's own shape, the lattice data stated at the declaration and read where the demand arrives. `f` receives `self`, `id`, and the previous value. Two instances that read each other iterate **together in one shared round** to a common fixed point, with the bound derived as the sum of the declared heights over the round's universe plus one; a lone instance keeps the `height + 1` per-instance ascent unchanged. A round over a node set that cannot grow reads the registered nodes and lists nothing, so it runs no `children` body that no step reads. A `children` body may therefore read a circular attribute; and a body that throws, one that selects an unknown id, or an evaluation without `children` is refused where it is read or listed, not by a round that never asks for it. The round still lists the graph in two cases: a kind declares `spawns` or a listed `nta` family, or a hand-built scope's `nodeOrder` does not name each of its nodes exactly once. There a listed node's `children` body that reads a circular attribute with `quotient = false` aborts with Nix's `infinite recursion`, uncatchably, while the same selection written on `imports`, which listing never runs, answers. A `children` body that a circular step reads takes part in the rounds circular attributes already have, as every other ordinary attribute does: same bound, same refusals. The selected names are what the round needs; a field of a child record that no step reads stays unforced.

The first three terms are Söderberg & Hedin 2013 §4.1's, and they are what makes the result well defined: *"a lattice of bounded height, that the semantic function is monotonic, and that a bottom value is provided as the starting point of the fixed-point iteration"* (printed 311; the condition itself is stated at §2.4, printed 305). The fourth, `quotient`, states whether `leq` orders a **quotient** of the value space rather than the raw values — a quotient instance evaluates by the per-instance ascent and is never a simultaneous member of a shared round, whose settlement needs antisymmetry. None of the four is derivable from an opaque `f`, so **the declaration is required and total** — an absent or malformed carrier is refused **by name** at the instance's first demand, never defaulted.

What the declaration buys:

- **The iteration bound is DERIVED, and it is a theorem rather than a cap.** At most `height` steps can strictly ascend from `bottom`, and one further step observes that none did, so `h + 1` step evaluations exhaust the ascent. That is the same form `leastModel` derives as `|atoms| + 1` and `cascade` as `maxDepth + 1`. The `maxIter` this replaces was a number chosen to bound cost, which is the other thing.
- **Equality is antisymmetry at the declared order**, so there is no `eq` knob to supply and no way to supply one. A convergence test unrelated to the ascent test is what lets a fixed-point combinator return a value its own step does not fix.
- **Three refusals, one per fact.** No declared carrier; a step the declared order does not ascend, refused at the first such step and naming monotonicity; and an ascent still running past the declared height, which refutes the *declaration*. The last two used to share one message, which named the iteration count and neither cause.

**Quotient carriers are admissible.** `leq` may order a quotient of the value space — key-set inclusion, a projection's order — because the theorem constrains the *declared* carrier and never requires it be the raw value's equality. What converges is then the class: raw values may still churn inside one, and a consumer needing finer stability declares a finer carrier. The price a quotient pays is stating its height, which is where an unbounded coarsening is refused by name instead of running to a cap.

**A quotient's answer says what it is.** Since what converged is a class representative and not a fixed point of the step, the value leaves the substrate marked, never silenced, and the evaluator splits its demand in two, decided by the declaration's `quotient` term and never by inspecting a value:

- `get` is the **raw** demand. On a `quotient = true` instance it refuses by name, catchably, before evaluating anything.
- `getRepresentative` is the **named** demand. It answers `{ _type = "gen-scope/quotient-representative"; representative; }`, and refuses by name on an instance that is not a quotient carrier.

Both sit on `eval`'s and `evalDebug`'s records and on every step's own accessor, so a step reading a quotient writes `(self.getRepresentative id "x").representative`. The tag is built where the value is **produced**, so the channels that reach it without an accessor — a child record's co-located `_eval`, `evalDebug`'s `getTraced`, a warm evaluation's prior — carry it too. The ascent is forced at the demand, so a height, antitone or closure refusal fires inside the caller's `tryEval` exactly as it does under `get`.

**What is not checked, and cannot be:** that `leq` is a partial order, and that `height` is large enough for the carrier it names. Both quantify over the whole value set. A `leq` that holds too often admits a non-ascent, which then fails to converge inside the declared height — so the height refusal is the ascent check's own control — while a `leq` that holds too rarely refuses a sound program, and nothing looks for those.

**What a circular step sees.** When `resolve` follows an edge attribute computed in the same round, it reads the previous level. This holds for both `imports` and `children`. For example, suppose the parent declares `M = m1` and `m1` declares `M = m2`. With the `neron` order, a step that imports just the visible `M` first proposes `[ "m1" ]`, then `[ "m2" ]`. That replacement fails the ascent check under set inclusion. A step that explicitly adds each binding to the previous imports reaches `[ "m1" "m2" ]`. That is the closure the step asked for. Only `m2` is visible as `M` on the settled graph. Where the selection only grows, the two agree. Where it does not, an accumulated entry says that it was selected at some step, not that it is a member now; gen-scope removes no such entry and refuses no such step.

**When is the binding final?** When only edges grow, the binding is stable if no weakly critical edge can still be added. Such an edge would leave a scope the query already reaches and extend the path by a label that can still lead to an accepted path. The condition is sufficient but not necessary (Rouvoet et al., *Knowing When to Ask*, 2020, Corollary 5.5). gen-scope does not check it. For the final binding, run the same query outside the round on the settled graph and compare its answer with any binding you kept.

#### `collectionAttr`

```nix
collectionAttr { combine ? null; filter ? _: true; } traverse extract self id
```

Traverse modes: `"imports"`, `"children"`, `"siblings"`, `"ancestors"`, `"neron"`, `"label:<name>"`, or custom function.

★ **This is a GATHER, and deliberately not an attribute-grammar collection attribute — the two run in opposite directions.** A collection attribute in the AG sense is declared at the *contributing* node: a contribution names the collection it joins, and the collecting node aggregates whatever chose to contribute. `collectionAttr` inverts that. The **collecting** node enumerates its own sources through `traverse`, and `extract` is applied to each one, so a node contributes because it happened to be in reach with the right shape — never because it declared anything. Nothing at a contributor names the collection, and adding a contributor is therefore not a local act. `AGENTS.md` files the same operator under "Gather over children / siblings / ancestors / imports", which is the accurate reading. The consequence a caller must plan for: reach and shape are the whole membership rule, so widening `traverse` silently widens the contribution set, and `filter` — not a declaration site — is where a caller narrows it back.

**`"neron"` traverse mode** — Specificity-ordered collection following D over I over P (local shadows import shadows parent) priority. Unlike `resolve` under mode `visible`, which returns a single shadowed result, `"neron"` returns all contributions from reachable scopes in specificity order, suitable for fold-based composition (e.g., collecting all modules, merging config fragments).

**It is a resolution**: every scope `neron.wf` (`parent* imports?`) reaches, each **once**, at its `<p`-least path under `neron.order` (`$ < imports < parent`, i.e. D < I < P), the sort stable so imports keep their declaration order. A collection gathers the reachable set, so a scope reached on two paths (a diamond) contributes once, at its most specific path, and a scope a node imports that is also its parent is still walked up as a chain member. `"ancestors"` is likewise the calculus's `parent parent*` under mode `reachable`, nearest first. Both keep the calculus's contract: a parent cycle is refused by name (D9), a store-context id is keyed by its text, and **a boundary mark withholds through them exactly as through `inherit'`, silently** — the withheld edge's scopes are absent from the answer, with no diagnostic there; the edge and its mark are read from the same resolution's `withheld` ([`resolve`](#resolve--the-one-resolution-calculus)). The one-hop traversals `"imports"` and `"label:<l>"` are likewise resolutions — `resolve { wf = l; }` under mode `reachable`, answering the targets of `id`'s `l` edges, each scope once, in the edge list's declared order — so a boundary mark at `id` withholds them silently, as it does the walks, and the letter means what it means in every resolution (`"label:imports"` is the import relation, `"label:parent"` the parent; the reserved letters `_` and `$` are refused). An evaluation that declares no `marks` is refused at them by name. `"children"` and `"siblings"` gather over containment edges, child → parent, letter `parent`, which the child authors: a child is gathered only if every one of its marks admits `parent` (the host's own marks govern only its way up), and a sibling is read up the asker's edge, so an asker whose marks refuse `parent` gathers no sibling. They read the edge with the calculus's one mark check and are not resolutions: no parent chain is walked. A listed child whose `.parent` is another node, or none, is refused by name rather than dropped (the listing still reports it).

**Every named mode reads marks and needs `marks` declared. A function passed as `traverse` is raw and reads none** (`collectionAttr { } genScope.childrenIds extract` gathers the list as built). Children built on demand are not listed, so they are not gathered, and nothing reports it. Nor is a node whose `.parent` is this one but which this one does not list; an inbound `parent` resolution does return it. A child a mark withholds is dropped silently; an inbound `parent` resolution's `withheld` gives the reason. A `marks` body that itself gathers from its own node's children or siblings is circular, as it is under `resolve`.

The neron traversal order (self → imports → parent, imports in declaration order) is a public, stable contract — it is the visibility order `<p` read over every reachable scope: collection determinism for ordered-list channels rests on this pin plus a left fold, so changing the traversal order is a breaking change. `combine ? null` is that left fold of `++` stated as a value — the same list, concatenated in one pass instead of re-copied per target — for the reason given at [`inheritAll`](#inheritall). A supplied `combine` is still folded left, which `test-traverse-children-supplied-combine-folds-left` pins.

```nix
# Collect all config fragments from local scope, imports, and ancestors
# `combine` left out of the options: the default IS the ordered-list concatenation.
config-modules = engine.collectionAttr { } "neron" (self: id:
  let n = self.node id; in
  n.decls.modules or null);
```

#### Parameterized attributes

A parameterized attribute is a bare function of `self id param`, written directly; no combinator wraps it.
`f self id` returns the closure `param: f self id param`, and that closure, never its applications,
is what the co-located `_eval` cache memoizes, so every application recomputes the body, even a
repeated call with the same `param` on the same node.

**The gap.** Sloane (2009), footnote 3, and JastAdd cache a parameterized attribute per parameter:
a memo table keyed by the argument, so a repeated call with an already-seen argument is served
rather than recomputed. gen-scope does not provide it. The need it would meet — memoizing a
function-aspect application per (aspect, context), measured ÷2.9 at 1000 hosts against re-applying
cold — is open work.

#### Other Combinators

| Function                                                               | Description                                                                                                                                                                               |
| ---------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `shadow { inner; outer; }`                                             | Inner shadows outer by key (Neron 2015 §5 Def. 1)                                                                                                                                         |
| `collectImports extract self id`                                       | Collect from imported scopes (Neron 2015 §2.4, rule I); the imports are `resolve { wf = imports; }` (mode `reachable`), so a boundary mark at `id` withholds them                         |
| `collect { filter? } extract self`                                     | Global collection (Tier 2, forces the full tree). Answers in [materialization order](#materialization-order) (`allNodeIds`), not codepoint key order                                      |
| `collectByKind type extract self`                                      | Filter by node type (Tier 2); same materialization order as `collect`                                                                                                                     |
| `followEdge label self id`                                             | Custom edge label targets (van Antwerpen 2018 §2.1): `resolve { wf = label; }` (mode `reachable`), so a boundary mark at `id` withholds them                                              |
| `collectByLabel label extract self id`                                 | Collect via custom edges, through `followEdge` (a boundary mark at `id` withholds them)                                                                                                   |
| `subtypeOf { wf; order; typeSubtype; fields ?; } self { sub; super; }` | Record subtyping (van Antwerpen 2018 §2.3, Fig. 4): true when every field visible in `super` resolves in `sub` to a field whose type is a subtype. [Details](#subtypeof-record-subtyping) |

#### `subtypeOf`: record subtyping

A record type is a scope, its fields are declarations, and an edge extends it with another record. `subtypeOf` decides van Antwerpen 2018's rule (§2.3, Fig. 4, `<:-Rec`): `sub` is a subtype of `super` when every field **visible** in `super` resolves in `sub` to a field whose type is a subtype of the wanted one.

```nix
subtype = subtypeOf {
  wf = wellFormed { alphabet = [ "R" ]; expression = "R*"; };          # which edges carry fields
  order = labelOrder { alphabet = [ "R" ]; layers = [ [ "R" ] ]; endOfPath = -1; };   # the nearest wins
  typeSubtype = { field, sub, super }:
    if sub ? ref && super ? ref then [ { sub = sub.ref; super = super.ref; } ]   # a field that is itself a record
    else sub == super || sub == "int" && super == "num";
} self;
subtype { sub = "point3"; super = "point2"; }   # true: `point3` has `x` and `y`, and `z` besides
```

- **Types are the caller's.** gen-scope stores whatever a language calls a type, so `typeSubtype` answers for two of them: a boolean, or the list of record pairs it reduces to. A contravariant position, a function's argument, names its pair the other way round. Any other answer is refused by name.
- **Each pair of records is compared once**, so a record that refers to itself is compared under the assumption that it holds. The paper states no rule for recursive records; this is the greatest relation its rule admits.
- **Fields are found by `resolve`**: a nearer declaration hides a farther one, a boundary mark withholds fields, and two declarations that tie are refused as an ambiguity.
- `fields` (`decls: decls`) says which declarations are fields, when a record also stores something else. By default all are.

### Structural Queries

Thin wrappers over `self.node` and `self.get`. These report the tree as built and read no boundary mark. `ancestors` here lists every ancestor; `collectionAttr`'s `"ancestors"` gathers only from those a mark lets the node see. Do not use a listing to decide what a node may see.

| Function                            | Source                   | Description                                    |
| ----------------------------------- | ------------------------ | ---------------------------------------------- |
| `parent self id`                    | `(self.node id).parent`  | Parent node ID                                 |
| `children self id`                  | `self.get id "children"` | Child nodes attrset                            |
| `childrenIds self id`               | `self._childOrder id`    | Child node IDs, in production order            |
| `containedAs self id`               | the producer's record    | The label of `id`'s containment edge, or null  |
| `ancestors self id`                 | Parent chain walk        | All ancestor IDs (cycle-safe)                  |
| `siblings self id`                  | Parent's other children  | Sibling IDs                                    |
| `descendants self id`               | Recursive children walk  | All descendant IDs (cycle-safe)                |
| `isAncestor self ancestorId id`     | `elem` check             | Whether `ancestorId` is an ancestor of `id`    |
| `isDescendant self descendantId id` | `elem` check             | Whether `descendantId` is a descendant of `id` |
| `nodesByKind self type`             | `self.allNodes` filter   | Nodes by type (Tier 2)                         |

## The well-founded engine

A second concern lives in this library beside the attribute evaluator: an engine that computes the meaning of a **rule program with negation**. It shares the evaluator's substrate and nothing else — no node, no attribute, no scope graph. What it computes is the **well-founded partial model** (Van Gelder, Ross & Schlipf 1991), and the reason it exists is the third value.

```nix
program = engine.mkProgram [
    { head = "t"; }                                    # a fact
    { head = "u1"; neg = [ "u2" ]; }                   # u1 :- not u2
    { head = "u2"; neg = [ "u1" ]; }                   # u2 :- not u1
    { head = "c1"; pos = [ "c2" ]; }                   # c1 :- c2
    { head = "c2"; pos = [ "c1" ]; }                   # c2 :- c1
  ];
# The interpretation is a prior pass's verdicts and carries no default; the first pass says `[ ]`.
model = engine.wellFoundedModel [ ] program;

model.trueAtoms       # [ "t" ]         — derived
model.undefinedAtoms  # [ "u1" "u2" ]   — CONTESTED: a cycle through a negative edge
model.falseAtoms      # [ "c1" "c2" ]   — UNFOUNDED: a positive cycle with no support
model.verdict "nothing-mentions-this"   # "false" — total on every string
```

**Why a third value.** A cycle through a negative edge has no meaning under the stratified semantics — Apt, Blair & Walker 1988 admit positive cycles and leave that shape without one. `UNDEFINED` is what the well-founded model gives it, and it is a **named verdict**, never a silence: `verdict` is total on every string, and an atom no rule mentions comes back `"false"` rather than as an absence the caller has to interpret. On locally stratified programs the model is total and equal to the perfect model, so nothing that already had a meaning acquires a different one.

**Stable-model existence is the refusal oracle, and it is NOT built here.** The engine constructs the well-founded model; deciding whether a program has a stable model is a harder problem and this library supplies no construction for it. Containment (well-founded ⊆ every stable model) is what keeps the pair coherent; it is not a decision procedure. Stated so a reader does not infer an oracle from the semantics it accompanies.

### The construction, and the two arms behind the door

`S(J) = lfp T_{P/J}` over the Gelfond–Lifschitz reduct is antimonotone, so `S²` is monotone; `W⁺ = lfp(S²)` from ∅ is the true set and `S(W⁺)` is the true-or-undefined set. The inner least fixpoint has two constructions and the door routes between them:

| arm                | construction                                                                 | expresses                                                | round count                               |
| ------------------ | ---------------------------------------------------------------------------- | -------------------------------------------------------- | ----------------------------------------- |
| `leastModelUnary`  | `builtins.genericClosure` — a C-level worklist, no accumulator, no recursion | **unary bodies only**; refuses conjunctive input by name | not observable (the done-set is C++-side) |
| `leastModelRounds` | one `T_P` application per round over a flat fold                             | every program                                            | reported                                  |

**And both arms refuse a STARTING SET outside the carrier, by name and with the same sentence.** A starting set is a set of ground atoms — `2^{HB}`, written in the encoding this library both produces (`genAttrs … (_: true)`) and compares (`==`, at the alternating fixpoint's outer test) — so `true` is a member's representative rather than a payload it holds. A seed carrying anything else is refused rather than canonicalised: the closure arm reads a member's NAME and rebuilds its answer canonically while the round arm carries the VALUE through, so the two arms computed *different things about a value the carrier does not contain*, and because the door routes on the program, **adding an unrelated binary rule changed a seeded atom's reported value**. Canonicalising on entry would make the arms agree, and it would admit a value outside the carrier and silently reinterpret it. On the closure arm the conjunctive refusal is raised FIRST — observable only at a directly bound call, where fixing the seed would not make that arm answer anyway.

```nix
engine.armFor program                            # "unary" | "conjunctive" — from the program
engine.leastModel { } program  # the door: routes, then delegates
```

**The routing is a property of the program, never a caller-selected mode.** A mode would let a caller select the engine that cannot express their program. The discriminator is the greatest **positive** body arity, and reading only the positive body is what makes computing it *once* sound: reduction deletes whole rules and deletes negative literals, and does neither of the two things that could raise that number — so a program routed once routes the same way for every reduct taken of it. A rule with one positive and one negative literal is therefore **unary**, which is worth stating because it does not look it.

**The price of conjunctivity is the loss of the closure arm**, and it is measurable: on unary input the two arms agree on the answer while the round loop costs a growing multiple of the closure, and on conjunctive input the closure arm cannot express the program at all. `leastModelRounds` runs unindexed for the first 8 rounds and switches to a one-watch semi-naive index from round 8 onward, avoiding index setup on shallow programs while keeping deep chains linear in rule evaluations (with `Θ(depth²)` `sets.bytes` from copying `derived` each round).

### Iterative encodings, and the accumulator discipline

Two constructions are excluded outright rather than merely not chosen, because both fail as **aborts** rather than as errors — `tryEval` does not contain either, so no in-language assertion can observe one and no caller can recover.

- **Per-atom recursion.** A self-applying loop costs one evaluator frame per iteration, so its descent depth is its iteration count. Every loop here is flat: a C-level closure or a C-level fold.
- **A partially-forced round accumulator.** `foldl'` forces its accumulator to weak head normal form — for a record, the record and not its fields — so a field written every round and read in none chains one update thunk per round.

`forceFields` is the answer, and it is derived from the accumulator's **own fields** rather than from a maintained list of them, so a field added later is forced without the discipline being re-applied:

```nix
engine.forceFields acc   # seq over every value in the record; a partial fix is no fix
```

**There are TWO abort signatures, and an engine armed for one misses the other.** Where the chain passes through a function application the descent exhausts the evaluator's call-depth guard first; where it is a bare operator there is no guard in front of it at all and it goes straight to the C stack. Measured on this host (nix 2.34.8 · `max-call-depth` 10000 · `ulimit -s` 8192 KB), on one loop over one accumulator at one round count, differing only in whether the forcing is applied:

| arm                                                                | boundary                      | signature                               |
| ------------------------------------------------------------------ | ----------------------------- | --------------------------------------- |
| `unforcedCall` — the counter chains through a function application | green 9995, aborts 9998       | `CALLDEPTH` (`max-call-depth exceeded`) |
| `unforcedOperator` — the counter chains through `+`                | green 45000, aborts 45500     | `CSTACK` (`stack overflow`)             |
| `forced` — the same loop under `forceFields`                       | **green at 50000**, past both | —                                       |
| `tryUnforced` — the unforced arm wrapped in `tryEval`              | **dies** at 50000             | the abort is uncatchable                |

Re-run: `./ci/bench/engine-ceiling.sh`. A sweep in which a signature does not fire reports `INVALID` rather than passing: a green row from an evaluation that could not have observed an abort says nothing.

**The round bound is a theorem, not a cap.** `T_P` is monotone and its iteration from ∅ is increasing, so at most one round per atom can be productive and one further round observes that none was. `|atoms| + 1` is the number of steps the recursion would itself have taken. Nothing refuses at it, and `converged` rides every result so an unconverged answer is visible rather than inferred.

**And the loops are flat, which is a measurement rather than a reading of the source.** A self-applying loop cannot pass `max-call-depth` at all — its descent depth *is* its iteration count. Both loops are green **past** that guard: `leastModelRounds` at **12001 rounds** and `wellFoundedModel`'s outer loop at **10002 outer rounds**, against a guard of 10000. The first is an arm of `./ci/bench/engine-ceiling.sh`; the second costs minutes (outer rounds × two least-model passes × ~20000 atoms) and is run on its own rather than in the sweep.

### Ceilings

| surface                                | ceiling                                                                         | disposition                                                    |
| -------------------------------------- | ------------------------------------------------------------------------------- | -------------------------------------------------------------- |
| `leastModelUnary`                      | none found                                                                      | states no ceiling; refuses nothing on size                     |
| `leastModelRounds`                     | none found to 12001 rounds — past the call-depth guard                          | states no ceiling; refuses nothing                             |
| `wellFoundedModel` outer loop          | none found to 10002 outer rounds — past the same guard                          | states no ceiling; refuses nothing                             |
| `leastModelUnary` on conjunctive input | not a ceiling — a **refusal by name**, since the arm cannot express the program | throws, naming the arm and the offending rule's head and arity |

The round counts above are where the loops were **run**, not where they were pushed to failure — but they are past the **call-depth guard**, which is the reading that settles the encoding. Neither is near the **C-stack** boundary at ~45500 and neither can cheaply be: cost is rounds × rules, and the outer cell already costs 465 s at 10002 rounds. What carries the construction claim there is the controlled forced/unforced comparison above, not a cliff-region reading of the engine itself.

### The partition, the bound, and the warning the result carries

The engine does not partition. Strongly connected components and the condensation are [gen-graph](https://github.com/sini/gen-graph)'s concern, and this engine **consumes that library's one published front door**:

```nix
# `[ ]`: a prior pass's verdicts; required, so the first pass says so
solved = engine.solve [ ] program;
solved.condensationDepth   # read from the door, reported as the door reports it
solved.provenance          # [ ] inside the verified bound; one plain-data entry past it
```

What the door is handed is the **unsigned** dependency accessor (`program.dependency`), because mutual reachability is a property of the unsigned relation; the sign labels sit beside it (`program.signs`) as the labelled view, and nothing here asks the door to carry a label.

**The engine constrains nothing on cost.** It accepts any program the semantics does not refuse and costs what it costs: no depth, size or shape makes a program inadmissible. `verifiedDepth` is an **acceptance** bound — what has been verified, never what the engine permits — and past it the engine **warns**; it does not refuse. A runtime refusal past a stated depth would make cost into correctness.

**The depth is paid only if the warning is read.** Measured on one 2049-atom chain: forcing `solve`'s `trueAtoms` costs about 470 ms, forcing its `provenance` about 1000 ms. The difference is the condensation, and it is demand-driven like everything else in this substrate — the field is on the result and cannot be dropped, but nothing computes it until something reads it.

**The warning rides the result.** It is a value the caller receives, never a side channel: a printed warning goes to stderr, which the evaluation cache swallows after the first run, and a debug-only field is invisible in ordinary use. A field that *is* the result survives caching because it is what was cached. It is plain data, so it crosses an evaluation boundary as itself. It is **not** the semantics' third value — `UNDEFINED` is a verdict on an atom inside the model; this accompanies a successful operation.

```nix
engine.verifiedDepth
# { depth = 2049;
#   derivation = "the greatest condensation depth at which every arm of
#                 ci/bench/cost-classes.nix completed with converged=true, …";
#   fixtures = [ "chain" "cycle" "blocks" "blocksWide" "deepContested" "layers" ];
#   environment = { nix = "2.34.8"; maxCallDepth = 10000; stackLimitKb = 8192; };
#   reDerivationOwedOn = [ … ]; }
```

**The figure is never a bare number.** It is derived at implementation from the engine's own measured cost curve, recorded with its derivation, and re-derived whenever the engine changes — `reDerivationOwedOn` names the four constructions whose editing owes one. Re-run: `./ci/bench/cost-classes.sh`, whose default ladder is what produced the figure. The ladder as measured, wall ms, most expensive arm per rung:

| rung `d` | chain | blocks | deepContested | layers | greatest condensation depth |
| -------- | ----- | ------ | ------------- | ------ | --------------------------- |
| 128      | 789   | 805    | 852           | 971    | 129                         |
| 512      | 833   | 817    | 1825          | 3396   | 513                         |
| 1024     | 864   | 849    | 4636          | 10776  | 1025                        |
| 2048     | 916   | 907    | 18867         | 43771  | **2049**                    |

Each cell is a separate `nix-instantiate`, so every figure carries the evaluator's startup — around 440 ms on the `model` arm and around 780 ms on the arms that load the door, read at the 8 rung. That is nearly all of every `chain` and `blocks` cell, at every rung, and little of the `deepContested` and `layers` cells at 2048. The ladder is read for **what completed**, not as a cost model. The `model` arm is the engine's own cost; the `depth` arm is the model **plus** the door, so the door's price is the difference between them and never the `depth` reading.

No figure here is a budget and none is offered as one. Whether a curve is adequate for the fleet the engine is for is a judgement, made by a person reading it, and no threshold is manufactured to make it runnable.

**The detector detects; it does not act.** A bound derived from the measured curve cannot be failed by that curve, so the signal is not "the benchmark exceeded the figure" — it is a re-derivation moving the verified depth **downward**, compared under three pinned terms:

```nix
engine.acceptanceSignal { baseline = <recorded>; reading = <fresh>; }
# → { signal = "unbaselined" | "voided" | "fired" | "steady"; reason = "…"; }
```

A change to the fixture families, the derivation function, or the environment terms **voids** the comparison rather than passing or failing it, and a fresh baseline is owed. A fired detector is a **signal to a judge**, who takes the retreat or declines it; nothing here executes anything. And it detects **regression, never inadequacy** — an engine whose first verified depth is far too low regresses against nothing and this stays silent, which is why the first run reports `unbaselined` and why the judge is a person.

### The ordered fold

```nix
engine.foldContributions model op init contributions   # `foldl'`'s `op init`, the list last
# → { value; admitted; contested; }
```

Contributions combine in the order they were **declared**, and the fold reads no strength annotation: positional authority is the substrate's, and a priority algebra is the module system's own. A priority is content — a value carrying meaning — which the substrate must not interpret and which may not cross an evaluation boundary; an ordered contribution list is plain data. Nothing is sorted, deduped, or filtered by rank, because the list's order *is* the authority.

A contribution whose gating atom is **UNDEFINED** is not admitted and is not dropped either: it comes back in `contested`. A gate that is FALSE is neither — it did not happen, which is a different fact from being undecided.

## Staged minting

A third concern, and the only one that **builds** a graph rather than reading one. `mintStrata` takes the emitters a program declared and returns the scope graph they describe: a node map keyed by identifier, one labelled edge per relatum, the number of strata the run walked, and the driver's leftover partition carried through.

```nix
mintStrata
  kinds       # the schema stratum's already-evaluated output
  emitters    # [ { pass; identifier; kind; relata; content; site; } ] — the fixed item set
# → { nodes  = { <identifier> = { identity; kind; content; }; };
#     edges  = [ { from; to; label; } ];   # one per relatum, carrying the identity's own label
#     strata;                              # the number of distinct declared passes the run walked
#     unrun; }                             # the driver's leftovers — empty on every run, by theorem
```

**Neither the identity authority nor a frozen set is an argument, and both absences are load-bearing.** `hashIdentity` is [gen-identity](https://github.com/sini/gen-identity)'s and reaches the minting module by injection from `lib/default.nix`, which is what makes the count of minting authorities a fact about the dataflow rather than a rule an author obeys — the module has no library of its own to reach for and no second derivation to drift. Identity is minted inside the evaluation doing the constructing, which is the **constructing** side of that boundary: a constructor taking an authority as a parameter owns the value it emits rather than borrowing it. The rejected arm of the same ruling is why nothing of gen-identity is re-exported under this library's name — re-exporting another library's value re-exports *its* build — so what the seam adds to the export surface is this entry and nothing else. A caller-supplied frozen set is absent for a different reason: it would be forgeable, and a forgeable frozen set is a rule authors must obey rather than a construction. Stratum 0 therefore resolves against `{ }`.

### The three vocabularies

The substrate separates them and the entry never merges them:

| Term           | What it is                                                                                                                                                                                         |
| -------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| **identifier** | A string — the scope graph's own vertex name. It is what an emitter writes when it names a relatum, what keys the node map, and what an edge endpoint names. The root has one and has no identity. |
| **identity**   | The authority's output, `"<kind>:" + digest`. Minted once per identifier, by `hashIdentity` and by nothing here.                                                                                   |
| **label**      | A relatum's role in the relation. It keys the identity *and* is the token the incident edge carries, so choosing a label is choosing a traversal token.                                            |

### The identity key set

**The keys are the relatum labels plus the node's own identifier**, under a reserved label, and the second half is forced rather than chosen. The binding case is given whole — *a kind whose identity keys are its relatum labels and whose values are the relata's identities* — and the authority refuses a preimage with no keys by name. But **not every vertex of a scope graph is a binding**: an emitter with no relata is admissible, is most of a real emitter set, and under the relatum-labels-only reading has no identity to mint at all — while a relatum-free node that other emitters name must have one to resolve to. So some key is owed. Two readings are refused with their reasons, so neither is re-proposed:

- **Key the content.** Refused because it is the one thing the staged construction forbids: a later pass contributes content to an already-minted identity, so an identity that moved when content arrived would re-mint on every contribution. Content-independence is exactly what lets two emitters of one relation reach one node.
- **Key the kind alone.** Total, and refused on the mint's own ground for the zero-relatum binding: it would collapse every relatum-free node of a kind onto one identity, which makes the identifier→identity map many-to-one and takes the information out of resolution — the map's whole job.

The one property ruling 4 states about **values** is untouched: every relatum's value is that relatum's resolved identity and never its identifier, because hashing a relatum's declared name would make one node's identity a function of another's spelling.

### A pass is a stratum, and the set it resolves against is frozen

Apt, Blair & Walker (1988) build the standard model of a stratified program one stratum at a time, each closed before the next begins. A minting pass is that stratum: when pass N runs, every earlier pass has finished and the identities it settled are closed, and a relatum resolves against **that** set and no other. The consequence a reader feels is that **a cycle among minted nodes is inexpressible**, because writing one would require a pass to see its own output. There is nothing to detect because there is nothing to express.

The schedule is the **distinct declared passes, ascending** — not a range over the declared maximum and not a topological sort. A program declaring passes 0 and 1000000 runs two strata, not a million empty ones. `strata` is reported and compared against nothing.

### The two refusals

They are different in kind, and both are `throw`, so both are catchable — a refusal a caller cannot catch is a refusal no test can assert on.

- **An identifier that does not resolve** is refused at **mint** time, naming the relatum, its label, the kind being minted and the emitting pass. Three failures reach it and they differ only in why the lookup missed: a same-pass relatum (not in the set, which holds strictly earlier passes only), the root (an identifier with no identity), and a name with no entry.
- **Contributions that disagree** are refused at **merge** time, after minting has already succeeded, exactly as a module system refuses two conflicting definitions of one option. That message names the identity, the key and both emitters' sites — ordered by their own text rather than by the order the emitters arrived in, since within a pass there is no order and a message that moved under a permutation would stop being a property of the program.

Within a pass there is no order at all, so the only outcomes an unordered fold may have are agreement and refusal. Each emitter naming an identifier contributes an identity and a set of content keys, and both merge by one rule: identical collapses, conflicting refuses. A collapsed string carries every emitter's store contexts: a content value, the identifier, the kind and each relatum. A collapsed top-level derivation (`type = "derivation"` with string `outPath`) compares by `outPath` alone without walking its body and checks store-path contexts across `outPath` (and `__toString` when present) through `prelude.absorb`, refusing by name if the kept derivation would drop a twin's context. Because the kept value is the lexicographically first site within a pass (or the earlier pass), the verdict is deterministic by site whenever sites within a pass are distinct; where two emitters in the same pass share identical site text, arrival order decides (`[d, contextless]` serves, `[contextless, d]` refuses by name). Likewise, a context-bearing derivation before a contextless twin serves while the reverse refuses by name, as in `gen-view`, and a derivation whose `__toString` returns a contextless string (`d // { __toString = _: "plain"; }`) before `d` refuses by name (dropping `d`'s stringified context), while the swapped order (`d` before `d // { __toString = _: "plain"; }`) serves `d`. Two emitters colliding on the same composite key (a list or non-derivation attribute set) force both whole records deeply before `==` (including any unshared keys added by later emitters), as before; no promise is made about nested contexts. Cycles and shared DAGs behave as before; nested equal strings or bare derivations inside colliding composites that survive whole-record forcing keep the first emitter's contexts only (silent), and two separate structurally equal self-containing non-derivation values still overflow `==`: both remain open defects, not exceptions. An edge's `from` and `to` may carry context: turn them into a key before using them as an attribute name. Because the identity is a total function of the kind, the identifier and the resolved relata, agreement on the identity **is** agreement on the kind and the relata, so no separate check for either exists to drift.

★ **The cross-pass arm of that rule is PROPOSED rather than settled, and a reader must not take it for ruled law.** A later pass naming an already-frozen identifier contributes content and never yields a second node — that half is settled, and where the contribution agrees or adds a key the behaviour is indistinguishable from same-pass agreement. What is not settled is a later pass **disagreeing** about a key an earlier pass had already settled. The mint's own rule leaves it open: two emitters of one identity yield one node with contributions from both, and how those contributions compose is not settled there — that is the substrate's general content rule. The entry refuses there **as a proposal pending that rule**. The argument for it, offered rather than asserted: the freeze ranges over membership while the map's values may be revisited, but a stratum's output is closed when the next begins and the standard model only ever grows, so a later pass *adding* a key is revision while a later pass *replacing* one is retraction — and retraction is what stratification exists to keep out of a fold. The argument against is equally available and is why this is not stated as law: pass order **is** contribution order, so a later contribution is an ordered one, and the module-system analogy admits a later definition winning. Whoever rules the general content rule rules this line, and if it goes the other way the change is the merge's disagreement branch and nothing else.

### What the entry does not do

- **It refuses nothing for being large.** No cap, no ceiling, no budget: the schedule is what the emitters declared and no number here refuses a program for its size. The frozen set is an attrset rather than a list of records because resolution is a membership test plus a lookup per relatum, and over a list that is a scan inside the pass loop — a cost argument, deliberately not a refusal.
- **It does not rewire the kind cascade.** `resolveClaims` runs its own bounded loop over its own subject and publishes its own wiring; nothing here calls it and nothing there calls this. The two are separate constructions that happen to share a library.
- **It asks the graph nothing.** The `graph` formal reaches the module and stops — no line applies it. What the entry publishes is the graph's **content** as plain data; answering reachability and partition questions about a graph already built is a different phase's work, and the emptiness is what says the minting run asks none of them.
- **It forces the graph shell, not arbitrary caller content.** Each stratum forces its settled records' own fields (`identity`, `site`, `content` weak head normal form) in the round that produced them, and the return forces every node's identity, kind, content shell, and collapsed keys' quotients alongside `edges`, `sites`, `strata` and `unrun`. Every minting, merge-conflict, and context-loss refusal therefore fires at the call — even for a caller who reads only `strata` — without deep-walking arbitrary caller `content` payloads. Real derivations (top-level or nested in records and lists) are served as singletons without walking their bodies, and a throw inside an unshared `content` field is served until a consumer reads it when no composite key of the same node collides; where a composite key of the node does collide, both colliding records are forced whole, as before.

### Argument bindings

`argumentBinding` mints the identity of the binding that supplied an argument, beside `mintStrata` and through the same authority. A non-entity formal (`pkgs`, `lib`) has no identity of its own, since its content is excluded from identity, so the binding that supplied it is the identity an instance's preimage carries for it.

```nix
argumentBinding {
  scope;          # the IDENTIFIER of the scope that introduced the binding, never an identity
  name;           # the argument name
  supplyRoute;    # "context" | "specialArgs" | "moduleArgs" | "wrap", closed
  definer ? null; # required exactly on "moduleArgs", refused on every other route
}
# → "argument-binding:<digest>"
```

- **The route set is closed.** A misspelt route is refused by name rather than minting an id that matches nothing, and the set grows by ruling, never by accretion.
- **`scope` is the scope that introduced the binding**, never the one reaching it, so an inherited binding is one id for every inheriting scope and an override is a new id. That is the caller's obligation: a constructor handed `scope` cannot tell an introducing scope from a reaching one.
- **Scope is an identifier, never an identity**, and `scope`, `name` and `definer` are non-empty. Both are the caller's obligations, not enforced: an identity-shaped `scope` and an empty `scope` or `name` mint. The one empty input refused is a `moduleArgs` `definer`, since `""` would satisfy "requires a definer" and make every module so keyed one binding.
- **Minters of different routes at different gen-scope pins never need to agree**, because `supplyRoute` is in the preimage: gen-merge's `specialArgs` and `moduleArgs` ids and the applying party's `context` ids are distinct by construction. That assumes one minting party per route; `wrap`'s minter is unnamed, and two parties minting one route at different pins are not covered.

## The demand cascade

A fourth concern, and the second stratified one. A **claim** is something an author asks for and a resolver satisfies; a **kind** says how a claim of that sort is resolved and what it may ask for in turn. `resolveClaims` runs the claim multiset down the kind registry's depth measure and returns what was provisioned, what was wired, and the record of how.

The word "demand" here means demand-driven evaluation and it means only that. The request value is named for what it is.

```nix
resolveClaims {
  ctx ? { };    # the caller's constant context, handed to every resolver unchanged
}
  kinds         # a registry from `mkKinds`, or the list of declarations to mint one from
  claims        # [ claim ] — a list, order significant
# → { resources = { <kindName> = { <resourceKey> = value; }; };
#     wiring    = { <id_hash> = { subject; byKind; entries; }; };
#     unrun     = [ instance ];   # what the loop created and did not settle
#     trace     = { claims; resources; wiring; }; }
```

**This construction imports one module of the library and only one.** `lib/cascade.nix` takes `forceFields` — the round-loop forcing — from `lib/least-model.nix`, which is the module staged minting takes it from as well, rather than either of them writing a second copy of a discipline that agrees only for as long as someone keeps two copies in step. Nothing else of the evaluator, the engine or staged minting is reached from here, and nothing there reaches this: the cascade is handed `{ prelude, algebra }` and no more, `algebra` being gen-algebra's mark readers (`hasMark`, `markOf`) a kind value is read through.

### The registry, and what registration decides

`mkKind` builds one kind **declaration**; `mkKinds` is the one producer of **kinds**, a left fold over an ORDERED list of declarations that mints each against the kinds declared before it, and it publishes the per-kind `depth` measure with its maximum.

```nix
mkKind {
  below ? [ ];       # kind NAMES ranked under this one: what its resolver may emit sub-claims of,
                     #   and what a node of this kind may expand into
  resolve ? null;    # OPTIONAL. Applied to the resolver view and then to `ctx`; returns a record
                     #   whose `resources` (a set), `wiring` (a set or a list) and `claims` (a list)
                     #   are each optional, and which is CLOSED to those three — any other key
                     #   is a named refusal, while `{ }` remains a legitimate empty answer
  spawns ? { };      # label → { produced = <kind>; builder = self: id: …; }. Every `produced` must
                     #   be in `below`; the substrate stamps `kind` from `produced` and the label
                     #   (read by `containedAs`), so a builder chooses neither, and a child's `id`
                     #   from the key it is returned under. Entries compose in `below` order of
                     #   their `produced`, then by label (bytewise) within one kind
  nta ? { };         # name → builder: the recursive NTA channel, children of the host's own kind
  dedupKey ? null;   # groups claimants; required together with `foldFragments`
  foldFragments ? null;  # merges a group's resource fragments, handed as contributor edges
                     #   `[ { site; value; } ]`; required together with `dedupKey`
  kindValue ? null;  # the kind's gen-schema kind value (e.g. `schema.host`), carried by the kind
                     #   and stamped on every node of it; a name or an unminted record is refused
} name               # a string; the registry's key, a claim's `kind`, and a node's `kind`
```

**A kind carries its declaration as a value.** gen-scope takes no gen-schema input: a kind's `kindValue` is handed in, and the door reads the tagged sum gen-schema stamps (`kind`, `__mint.minted`) and mints nothing. A string is a reference and a hand-written `{ kind = ...; }` carries no mint, so each is refused by name at `mkKind` and again at the registry door. A node built by `mkRoots`, a spawned child and an `nta` child carry their kind's value as the record field `kindValue` — only in a scope where some kind declares one, chosen once per scope and once per produced kind, so a scope whose kinds declare none keeps its node record and pays nothing per node. The registry's coherence check compares values by their marks, never by `==`, since a value holds functions.

**A node's value is its kind's, and nothing else chooses one.** A spawn builder returning a child that carries `kindValue` is refused by name, beside its refusal of a builder-chosen `kind`: the value is the produced kind's, stamped by the substrate. The evaluator's door refuses a hand-built node of registered kind K carrying a value whose mark differs from K's — walked only in a scope whose registry declares some value, so a scope declaring none pays nothing per node. Two readings are deliberate: a hand-built node **omitting** the field is admitted and stays kind-blind, refused by name at `sel.kind`; and a node carrying a value in a scope whose registry declares **none** is admitted, and that value is authoritative — it is the node's own declaration, with no registry declaration for it to contradict.

**This is the substrate's kind registry, and `resolve` marks one vocabulary inside it.** It began as the demand vocabulary with `resolve` total — a kind that could not answer a demand was not a kind — and that made it unusable as the home of the **node** kind order, because a structural node kind has no demand semantics and requiring it to invent one imposes a vocabulary it has no use for. A second registry over the same rank primitive would pay the price this library states twice: two copies of a discipline agree only for as long as someone keeps them in step. So `resolve` became an option. **Demand kinds are the subset that carry it**, and a claim naming a kind without one is refused **by name at the run**, where the caller is and where the kind can be named. The requirement moved to its consumer; it did not disappear.

**`dedupKey` and `foldFragments` are refused apart.** Grouping and merging are only meaningful together, so the pairing is a registration-time error rather than a resolution-time surprise.

**A `spawns` entry producing a kind outside `below` is refused at construction.** That is what makes a non-descending node expansion inexpressible rather than detectable — see [`derived-children`](#derived-children--second-stage-synthesis-declared-on-the-kind-it-expands-from).

**Kinds are minted by a staged fold, and the depth is its witness.** Krishnan & Van Wyk (2012, Fig. 7 and Theorem 3) make termination follow from the EXISTENCE of a well-founded ordering on the nonterminals; Söderberg & Hedin (2013) §7 restate it as ordering node types so that each new NTA has a lower order than its host. The fold CONSTRUCTS that ordering's witness instead of deciding a relation for one. It is `mintStrata`'s frozen-set move: a declaration's `below` names resolve only against the kinds minted strictly EARLIER in the list, so a same-position or later name misses for the same reason a nonexistent one does, and the miss is one named, catchable refusal — *kind 'k' names 'x' in `below`, which no kind registered before it carries*. **A self-naming or cyclic `below` is therefore inexpressible, never detected:** no cycle check exists anywhere, and none is needed. A duplicate name is refused ahead of the fold, because a second declaration would otherwise resolve its `below` against the first.

A minted kind carries its resolved `below` RECORDS as `belowKinds` beside the declared names, and `depth = 1 + max { depth b : b ∈ belowKinds }` (0 for none). Every record a minted kind reaches was minted before it, so the records form a finite DAG by induction on list position and `depth` strictly decreases along every resolved edge. Each kind's depth is computed once, when it is minted, so a shared producer is never re-expanded. ★ The universal is scoped to records the fold produced and nothing record-updated: `//` keeps the `_type` tag, and a knot tied through `belowKinds` by a recursive `let` is a forged value, out of scope. What an ordinary `//` edit can reach is refused by name at the evaluator or at the registry door.

**Admissibility depends on list order; the minted registry does not.** Every admissible order of one declaration set mints the same `depth`, `maxDepth` and `below` for every kind, because `depth` is the longest descent through the declared relation and no position enters it. What is NOT invariant is admissibility: a list declaring a host before a kind its `below` names is refused by name, though another order of the same declarations is admitted. That is why the attribute-set form of `mkKinds` is retired and refused by name: an attribute set has no order to mint in, and ordering it by name would make admissibility a function of spelling.

**A registry is a TYPE, not a provenance.** The evaluator's and `mkRoots`' doors admit any attribute set whose `kinds` maps each name to the kind `mkKinds` minted under it — a registry assembled by hand, or a `//` merge of two, included — because every minted kind is in the domain and so is any collection of them. They refuse a registry holding a declaration, as a type error naming it, and a registry whose name map disagrees with a kind some entry resolved: two different kinds filed under one name, compared on `name`, `below`, `depth`, the `spawns` labels with each entry's `produced`, the `nta` key set and the on-demand `nta` names (builders are functions and are not compared). Termination does not rest on that refusal — the evaluator follows the records each kind resolved, so a merge cannot re-route a spawn chain — but a reader looking a spawned node's kind up by name would silently get the other kind. The check is one pass over the entries and their resolved `below`, paid per door crossing and never per node.

**The registry validates its own intake and does not delegate that to the constructor.** `mkKind` refuses a non-string `name` and a `below` that is not a list of them, at the construction site where the author is. That is not enough on its own, because `mkKinds` receives whatever a caller hands it and a record that never passed through `mkKind` carries none of those guarantees. A precondition a function's OWN evaluation depends on cannot be delegated to a constructor its input may not have visited.

### The claim

```nix
mkClaim {
  kind;        # a kind record, or a kind NAME
  subject;     # the thing claimed about; needs a string `id_hash`
  # …payload   # everything else, passed through to the resolver
}
```

The payload is what remains after `kind` and `subject` are taken out, and it may not shadow the engine's own field names — `_type`, `_path`, `_reserved`. A payload claiming one of those is claiming a channel already spoken for, and letting it win would mean a resolver reading an engine field an author wrote. `kind` and `subject` are reserved too and are NOT in that list, because they are not shadowable: an author writing `kind` has SET the kind rather than shadowed it, and a check over a domain two of whose members no input can reach reads as coverage it does not have.

The kind is canonicalized in the refusal chain's condition rather than bound as a field of the record returned. A record is already in weak head normal form before any of its fields is looked at, so a malformed kind bound as a field is a refusal that TRAVELS — firing wherever something finally forces that field, arbitrarily far from the site an author can fix.

**A resolver sees the claim's own fields plus `_path`, and `ctx`.** It receives no resolved state at all: no resources, no wiring, no trace, no partial view of the run. This is the emission ⊥ consumption invariant of the claim/provide design — what a resolver EMITS and what it CONSUMES are separated by the schedule rather than by a discipline an author keeps, so no resolver's answer can depend on where in a stratum it ran. The engine's bookkeeping channel is stripped; everything else the claim carries, including its type marker, is passed through, and that list is the whole of it.

### The schedule is the measure

The run visits strata in DESCENDING depth, `[ maxDepth … 0 ]`, because a kind at depth `d` emits only into strictly smaller depths: here EARLIER means LARGER. That list is consecutive integers read straight off the measure — no sort, no ties, no tie-break — so a claim's position in the run is a function of the relation and not of which valid answer an ordering algorithm happened to return.

The schedule's LENGTH is the loop's bound, and it is a theorem rather than a budget. `depth k = 0` where `k` has an empty `below`, else `1 + max { depth b : b ∈ belowKinds(k) }`; every resolved edge therefore strictly decreases it, and a strictly decreasing natural-number measure exhausts in `maxDepth + 1` rounds by Noetherian induction on ℕ. Nothing here tests for convergence and nothing here caps the iteration.

★ **No primary is claimed for the descent, and that is a different answer from the completeness paragraph below.** Termination on a strictly decreasing ℕ-valued measure is classical mathematics: it implements nobody's result and carries nobody's name. What IS this library's own is the construction the descent runs on — a depth measure minted with each kind rather than decided over the finished set, and a schedule that IS that measure rather than a linearisation of it. That novelty is an absence claim, so the search stands behind it: the stratification literature this project holds (Apt, Blair & Walker 1988; Przymusinski 1988; Gelfond & Lifschitz 1988; Van Gelder, Ross & Schlipf 1991) fixes what a stratified schedule MEANS and what model it yields, and none of them derives a schedule from a registry's own relation. A primary that did would falsify the claim.

**Completeness is what stratification buys, and it is not a visibility rule.** When a stratum runs, every stratum earlier in the schedule has finished: its claims are resolved and its fact set is closed. That is what makes the per-stratum dedup fold over a kind's resource fragments meaningful, and it is the classical reason aggregation demands stratification. Apt, Blair & Walker (1988) stratify a program so that a relation occurring POSITIVELY in a stratum is defined within that stratum or below and one occurring NEGATIVELY strictly below (Definition 3, printed p. 96); the invariant that buys is the standard model built stratum by stratum, `M_i = T_{P_i}↑ω(M_{i-1})` (printed p. 108). Strictly-lower indexing is their rule for the NEGATIVE case and a sufficient condition for completeness, not the property itself — and this cascade has no negation anywhere, so what it takes from the construction is completeness alone. A resolver may read anything the caller handed it. If a negated read is ever added here, their second clause acquires a subject and the strictly-lower rule applies to it; that would be a change to this construction rather than something it absorbs quietly.

**A backward or same-stratum emission is not detected, because it cannot be written.** A sub-claim's kind must be a registered member of the emitting kind's `below` set, and every such member has strictly smaller depth hence a strictly later position in the schedule. There is no check to meet or miss.

### What the result is total on

`resources` carries an entry for every REGISTERED kind and `wiring` a key for every subject a claim was ABOUT — empty ones included. So a consumer reading past a missing key learns something definite: the key was never registered, rather than registered and quiet. The alternative makes "no claims of this kind" and "no such kind" the same observation, and nothing else in the result carries that difference.

That totality has to be READ by testing the key and not by defaulting it. Reading `wiring.${id}.entries` bare aborts on an unregistered subject with an interpreter error no `tryEval` contains. Defaulting the record with a shape that carries the field — `(wiring.${id} or { entries = [ ]; }).entries` — answers `[ ]` for BOTH cases and re-creates one call outward the very erasure the totality exists to rule out. Defaulting it with a bare `{ }` does not even reach that point: `{ }.entries` is the same uncatchable missing-attribute abort as the bare read, so it is not the milder of the two wrong reads. `if wiring ? ${id} then … else …` keeps both.

**`unrun` is what the LOOP did not settle**, and that is not the same as an unscheduled stratum. The run reads `depth` and `maxDepth` off the kinds it holds, never off a registry field a merged registry may have left stale, but a minted kind updated with `//` keeps its tag, and a `depth` written by hand is a value no fold produced. So "not settled" is reported as the difference between the claims the loop created and the claims it resolved — never as stratum membership in the schedule, which would be a PROXY: equivalent only while the depth map really is the rank of the relation, and wrong in exactly that case. Under such a registry a claim could go unresolved while the proxy called it scheduled, and its kind would report an empty entry, indistinguishable from a kind nobody claimed.

A claim the run did not settle is RETURNED, never thrown. Over a registry this library built the list is always empty — the measure is total on the registered names and the schedule enumerates its whole range — so `unrun` is a fact the caller can read rather than a coincidence they have to trust.

### The trace

Each resource key maps to the claims that produced it, each wiring entry to the claim that emitted it, and each claim to its parent chain, in global schedule order. This is why/derivation provenance in the sense of Cheney, Chiticariu & Tan (2009).

★ **The trace realizes no Green–Karvounarakis–Tannen provenance SEMIRING** — annotations carrying a `(+, ×)` algebra that composes under the query operators. These traces are records about a run, not algebraic values, and nothing computes with them. The library's one semiring is `whyModel`'s Irr(K_Why) (`lib/least-model.nix`), which never reads the trace. The rider is part of the citation and travels with it, because a provenance citation arriving on its own reads as a claim that the trace carries the semiring algebra; `whyModel` is the one place it is computed.

### What the registry does not establish

Written down rather than left for the next construction to discover, because the next construction is what builds on it. `resolve`, `dedupKey` and `foldFragments` are PRESENT on anything that registers, and each is APPLICABLE — a function, or an attribute set this evaluator applies. Applicability is gen-prelude's one definition, `isApplicable`: Nix's own call rule run on the value under a fuel of 32 `__functor` steps, because the chain has no bound and can refer to itself. A nested functor is served; a functor that reaches no function is refused by name, and one whose walk exhausts the bound is refused naming it.

Past the point of application the line is drawn where a check stops being POSSIBLE rather than where it stops being convenient:

- **Arity is not checked, and it is not checkable.** A resolver taking one argument is applicable, is applied, returns a value, and that value is then applied again — failing with the same uncatchable type error a non-function does. This language offers no predicate that decides how many arguments a value will accept. ★ It is the one member of the uncatchable class left open, and it is left open knowingly.
- **What a resolver's answer CONTAINS is unconstrained** — its VALUES, and nothing else about it. Whether a resource fragment is plain data or a function is not a property established anywhere in this library, and a consumer needing it must obtain it elsewhere. The answer's own SHAPE is not left open and never was: the record itself and the three containers the run reads off it — `resources` a set, `wiring` a set or a list, `claims` a list — are decided where the resolver returns, and the answer is forced through one binding so no path reaches a field without that decision. ★ The record itself is the WORSE half of that check. A resolver returning a list, a number or null is a type error nowhere, because every field is read through an `or` default: all three defaults fire and the claim contributes nothing, silently and byte-identically to a resolver that returned an empty set on purpose. Checking only the loud half would leave the quiet one exactly as it was. ★★ Nor is the answer's KEY SET left open: **the record is CLOSED to those three**, and a key outside them is a named refusal carrying the key, the closed set, the kind and the path. All three fields are optional, so an unrecognised key was once indistinguishable from a deliberate omission — a misspelled field read by nothing, a claim contributing nothing, and no one told. The closure is over the record's KEYS and not over the record, which is what keeps `{ }` a legitimate empty answer rather than collateral.
  - **The claim payload is OPEN and the result record is CLOSED, on purpose.** A payload is user-domain data this library carries opaquely, never reads, and cannot enumerate, so an unrecognised key there is the ordinary case and only the engine's own names are reserved against it. The result record is the substrate's contract with the run: its key set is enumerable precisely because the run enumerates it, so an unrecognised key there cannot be data addressed to anyone — it is a field this library was meant to read and did not.
- **What a `dedupKey` RETURNS is checked, but at application** — a non-string grouping key is a named refusal carrying the kind and the path, which is where the value first exists.

And the marker's limit is the scope of every completeness claim above. The intake is total on the shapes an ordinary caller can reach; it is not total against a caller who writes the constructor's token by hand.

## The fold vocabulary

The vocabulary an aggregation is written in, under ONE signature: `key: [ { site; value; } ]: v`. A fold is handed contributor EDGES, not bare values: one `{ site; value; }` record per contributor, where `site` is a string rendering of the contributing node's identity, written by the caller that holds the edge (the cascade writes `claim at path <json>`), and `value` is what it contributed. Every refusal names the contributor it is about.

```nix
folds.same        # key -> [edge] -> v        all fragments agree; returns the first's value, carrying every fragment's store contexts
folds.one         # key -> [edge] -> v        exactly one contributor
folds.list        # key -> [edge] -> [v]      the values, in pinned order
folds.set         # key -> [edge] -> [v]      first occurrence of each `==` class, in pinned order
folds.mergeAttrs  # key -> [edge] -> attrs    shallow merge; disjoint sub-keys required
folds.mergeAttrsDeep  # key -> [edge] -> attrs   union at every depth; equal leaves collapse
folds.byKey       # spec -> key -> [edge] -> attrs   a fold CONSTRUCTOR (see below)
folds.typed       # checker -> fold -> key -> [edge] -> v   `fold`, once every value passes `checker.verify`
```

The same shape serves both consumers, and BOTH are caller-side: a kind's resource `foldFragments`, where `key` is the resource key and the fragments are what the claimants of one dedup group contributed under it, and a caller's own wiring-splice combine, where `key` is the top-level wiring key. A fold written for either is usable at the other, and neither consumer has a vocabulary of its own. The library publishes no splice entry point of its own — `spliceWiring` retired, and `ci/tests/_fixtures/consumer.nix` carries the worked form a caller assembles from the published `entries`.

**It is a value algebra, which is why it is a module and not a section.** Nothing here knows about kinds, claims, strata or the run that schedules them. A fold is handed a key and a list and returns the one value that stands for the list. Two independent consumers reach it and neither is a `lib/` module: the cascade names it nowhere, and a kind's fold arrives as a FIELD on the kind, so the vocabulary reaches a run as the author's data rather than as an import.

**What aggregation rests on is guaranteed by the caller's schedule, not here.** An aggregate is meaningful over a COMPLETE fact set: Apt, Blair & Walker (1988) build a stratified program's standard model stratum by stratum, `M_i = T_{P_i}↑ω(M_{i-1})` (printed p. 108), each stratum reaching its own fixed point before the next begins. ★ And nothing in this module enforces it, which is the point of saying so here. These are total functions of the list they are handed; no fold can tell a closed fact set from a prefix of one, and a fold applied to a prefix returns a confident answer about the prefix. The cascade folds a kind's fragments only once that kind's stratum has finished, so a consumer that folds outside such a schedule has not weakened a check here — it has stepped outside the only thing that made the answer mean what it reads as.

★ **The vocabulary itself claims no primary.** That citation is the PRECONDITION's, not the algebra's — a distinction worth stating because a citation standing beside a module reads as though it covered the module. Which operators exist, the single `key: [ { site; value; } ]: v` shape they share, and the refuse-by-name discipline each carries are original to gen; no published result is being implemented. That is an absence claim, so the search stands behind it: the literature a construction of this shape would be expected to cite — catamorphisms and the Bird–Meertens formalism, Meijer's banana/lens calculus, Hutton's universality-of-fold treatment — is not held by this project, so no primary was available to verify a citation against and none is written.

**Order and arity.** Fragments arrive in the caller's pinned order and are never reordered or silently deduplicated; a fold wanting a canonical order imposes one itself. Every fold handles a one-element list, because a kind's fold is applied to singleton groups too: a group of one is still a group, and skipping the fold for it would make an aggregate's SHAPE depend on how many claimants there happened to be.

**`same`, `set` and `mergeAttrsDeep` are the three folds that collapse values under `==`, and each collapse is a quotient**. `set` is the declared dedup the order rule above leaves to a fold that says so: the first occurrence of each `==` class, in pinned order, idempotent, with `same`'s precondition (a path refused on the plain-data ground, since `set` reports no conflict). `mergeAttrsDeep` is the join of compatible partial maps: one `zipAttrsWith` pass per level, a key with one contributor returned UNFORCED (so a whole system under `nixosConfigurations.<h>` is never walked), attribute sets recursed into, leaves compared by `same`'s comparison in the deep merge's name at the full key, and an attribute set beside a leaf refused. A NODE is an attribute set that is neither a derivation (the skip predicate below) nor `_type`-tagged: `_type` is the module system's tag for an opaque value, so a tagged set is a LEAF. It is associative under any bracketing and commutative up to `==`: which twin is kept depends on order, and two `==` twins can differ where `==` does not look. `==` is blind to string context, so at all three folds the kept value carries its twins' store-context edges through gen-prelude's `absorb`, and a non-string collapse that would lose one is refused by name. All three refuse a set with `outPath` and other attributes that is not a derivation, even when no context exists. Cost: `mergeAttrsDeep` is linear in total keys; `set` is linear over strings (the text-keyed table) and O(n·u) over non-strings, which have no total key (`ci --tests-process` pins each). For an open key set, `mergeAttrsDeep` replaces a `byKey` spec nested by hand.

**Every fold refuses its precondition by name, and decides its KEY first.** The alternative to refusing by name is not a milder failure but a worse one — an evaluator type error, or a `toJSON` that cannot render what it was asked to. Neither is a value: `tryEval` holds neither, so what surfaces terminates the evaluation carrying no fold, no key and no contributor. The key check runs at every fold including `list`, which raises nothing to interpolate, because the signature belongs to the VOCABULARY rather than to its members: a fold that quietly accepted what the others refuse would make the one contract a caller is given untrue at the member they happened to pick. The edges are decided at the same door: the fragments must be a list of attribute sets carrying `value` and a string `site` (a non-string `site` is refused for the key's reason, since every refusal interpolates it), so a caller still passing bare values is refused by name rather than read wrong. ★ One residue is enumerated and argued, not silent: bare values that are themselves attribute sets carrying `value` and a string `site` are admitted and read as edges, because telling them from edges needs a mark a caller cannot also write, and plain data has none.

**`typed checker fold` verifies every fragment before folding.** `checker` is anything carrying `verify : value -> null | reason`, gen-types' checker contract read by shape (gen-scope takes no gen-types input), where a reason is a string or the envelope `{ message; … }` whose `message` is a string (a gen-types primitive's). The values are verified in pinned order; the first that fails is refused as `gen-scope.folds.typed: key '<key>': fragment from <site>: <reason>`, and only when all pass is `fold` handed the SAME edges, so its own refusals name sites too. A checker without an applicable `verify`, a `fold` that cannot be applied, and a `verify` answering neither null, a string nor such an envelope are each refused by name. **Why the fold is handed the edge rather than the caller re-siting its refusal:** a caller cannot reach a thrown message — `tryEval` drops it, and `addErrorContext` adds a trace frame while the message itself keeps a list position — so the site has to be in hand where the refusal is decided (provenance is the graph's).

★ **Every refusal that reaches a FRAGMENT names the key; the key check itself names the fold and the type it got instead.** That asymmetry is the point rather than an omission: a key that cannot be rendered is exactly the case where naming it is what would kill the evaluation, so the one refusal that cannot interpolate the key is the refusal about the key.

**`same`'s guard is a precondition of the comparison, not a repair of its diagnostic.** Nix's `==` is not an equivalence relation over values containing functions — it is not even reflexive there. A lambda reached through two evaluations compares FALSE against itself, while the same value slot compared with itself is TRUE by pointer identity. So over function-bearing fragments the fold would not answer "do these agree"; it would answer "did these arrive as one value slot", which is a fact about how the caller built the list. A PATH compares perfectly well and cannot be REPORTED: `toJSON` on a path that is not there aborts uncatchably, and on one that IS there it copies the caller's path into the store and renders the store path it just created. Both are refused where they sit, by a scan that descends into attribute sets and lists and skips only a value carrying the derivation marker, an `outPath`, and an `outPath` that is a STRING — deliberately not nixpkgs' `isDerivation`, which tests the marker alone and is a different predicate wearing a name close enough to be mistaken for this one.

★ The path arm is refused **even when the fragments AGREE** and no conflict message would ever have been built. The fold could have returned those; it does not, because the alternative is a precondition that holds only until two fragments differ — and a fold whose safety depends on its inputs agreeing has no precondition at all.

**`byKey` is a fold CONSTRUCTOR.** Each top-level fragment key `k` is folded by its own named sub-fold `spec.${k}`, under the diagnostic sub-key `<key>.<k>`. Fragments not defining `k` are skipped and pinned order is preserved among those that do. A fragment key the spec does not declare is a loud error — an undeclared key has no merge rule, and admitting it would mean picking one. It declares ONE level of nesting, which is the stock answer to "a shared resource with a per-claimant sub-entry"; deeper nesting is another `byKey` in the spec, written by the caller who knows the shape.

## The stratification driver

A schedule of strata walked once each, taking the instance's own stratum assignment as a parameter. It has one instance: **staged minting** applies it. The demand cascade, which is stratified the same way, does not go through this driver — it runs its own bounded loop over its own subject, and the two are separate constructions that happen to share a library.

The driver knows nothing about what an item is. Demands, kinds, minting and nodes occur nowhere in its code — they appear in its commentary and nowhere below it — and it imports nothing but the prelude's list primitives and the round-loop forcing it is handed.

```nix
stratify {
  schedule;    # the run order — the stratum universe, walked once each
  stratumOf;   # item -> stratum
  within;      # the order inside one stratum
  seed;        # the starting item set
  advance;     # { stratum, items } -> { emitted; settled; }
  describe;    # item -> a name for it (see below)
}
# → { settled;   # every stratum's settled output, in global schedule order
#     unrun;     # the items whose stratum the schedule never named
#     strata; }  # how many strata ran
```

A stratum's items are selected from everything seen so far — the seed plus what earlier strata emitted — which is what makes cross-stratum emission the mechanism it is rather than a special case: an item emitted into a stratum that has not run yet is simply there when that stratum's turn comes. The global order is stratum-major with `within` inside, as the composition of the two rather than a re-sort of the result.

**What stratification buys is completeness.** Apt, Blair & Walker (1988) build their standard model stratum by stratum — `M₁ = T_{P₁}↑ω(∅)`, `M_i = T_{P_i}↑ω(M_{i-1})`, `M_P = M_n` (printed p. 108) — and the content of that construction is that each stratum reaches its own fixed point before the next begins, which is the classical reason aggregation demands stratification, since a fold over a set still being added to answers about a prefix. This loop guarantees exactly that and nothing more.

★ **What is deliberately not here is a VISIBILITY RULE.** Their strictly-lower indexing (Definition 3, printed p. 96) governs a relation symbol occurring NEGATIVELY; a symbol occurring positively has its definition within `⋃_{j ≤ i} P_j` — the same stratum included. In their own gloss, each stratum defines new relations in terms of itself only positively and in terms of the relations from the previous strata, possibly negatively. So strictly-below is a conservative SUFFICIENT CONDITION for a negated read to be sound, not the property stratification delivers, and a driver enforcing it would be stricter than the theorem and would refuse programs the theorem admits. This one imposes no restriction on what an instance may read and hands out no frozen set. An instance that acquires a negated read acquires their clause 2 with it, and that is a change to this file rather than something it absorbs silently.

**`describe` reaches this file and stops.** It is never handed to `advance`, appears in no field of the result, and no line applies it: it is a declaration in the signature with no runtime role here. What it declares is that an instance placing items in strata owes a way to name one, and the live consumer of that obligation is the cascade's `emittedBy`, which writes the site into the instance's own refusals. It is required to be TOTAL — a description that throws on a malformed item turns a caller's diagnostic into an abort — and that totality is the instance's obligation, checked nowhere here, because checking it would be a refusal.

**The bound is a theorem about the measure, and nothing here ceilings it.** The loop runs once per element of `schedule`, and `schedule` is the stratum universe derived from the instance's own well-founded measure. Termination is Noetherian induction on that measure: an instance whose edges strictly decrease it has a finite stratum universe, and the loop visits each member once. No number here bounds a cost, nothing is refused for being large, and `strata` is reported rather than compared against anything. A ceiling would be the other thing — a number chosen to bound cost, which makes cost into correctness and constrains what a caller may express.

★ **No primary is claimed for the descent, which is a different answer from the completeness paragraph above.** Termination on a strictly decreasing measure with no infinite descending chain is classical mathematics and carries nobody's name. The Apt, Blair & Walker citation is COMPLETENESS's and covers none of it: their construction fixes what a stratified schedule MEANS, not that a given loop exhausts one. Two claims, two grounds — stating them together would let a reader take the round bound for a published theorem it is not.

**The walk is a fold, and every accumulator field is forced per round.** Nix does not reuse the frame of a call in tail position, so a recursive walk's descent depth is its iteration count and past the call-depth guard it aborts — an abort `tryEval` does not contain. The forcing is derived from the accumulator's own fields, so a field added later is forced without anyone re-applying the discipline.

★ **That discipline reaches the accumulator's FIELDS and stops there, and the difference is an instance's to know.** Each field is forced to weak head normal form once per round, which for a list field means the spine and NOT the elements. So a refusal written as `settled = throw …` ends the run at that round, even for a caller who only reads `unrun`; a refusal written as an ELEMENT of that list — `settled = [ (throw …) ]` — survives the whole run and fires only when some consumer forces the element, which may be never. An instance whose refusals must fire when they are provoked owes itself that forcing; nothing here can supply it, because forcing an instance's values to a depth it did not ask for is an evaluation policy and not a loop invariant.

**No refusals live here.** The driver throws nowhere. An item whose stratum the schedule does not name is RETURNED as `unrun` — nothing vanishes, nothing is refused, and the caller reads a fact instead of catching one. Emission into an already-run stratum is not detected either, because in the instances this serves it is inexpressible: a well-founded measure that strictly decreases across an emission edge leaves no such emission for an author to write. Any refusal an instance needs is the instance's own and rides on top of this one.

★ **One refusal IS reachable here and it is the evaluator's**, which is outside what "throws nowhere" claims. The argument record is a record door, so a missing field is refused by name, catchably, naming `gen-scope.stratify`, and a seventh field is admitted and never read.

**One structural precondition on `schedule`, named because nothing else names it: its members must be DISTINCT.** A stratum appearing twice is walked twice, and the second visit re-selects the same items and settles them again — the loop asks membership questions and never asks whether it has been here before. Both derived instances exclude it by construction rather than by check — the cascade's schedule is consecutive integers from a depth measure, and the minting instance's is the declared passes deduplicated before ordering. A caller whose schedule is neither owes the distinctness itself.

## Performance

| Operation                              | Cost                       | Memoized?                                                |
| -------------------------------------- | -------------------------- | -------------------------------------------------------- |
| `self.get rootId attrName`             | O(1)                       | Yes — `rootEval.${id}.${attrName}`                       |
| `self.get synthId attrName`            | O(depth) first, O(1) after | Yes — `node._eval.${attrName}`                           |
| `self.node rootId`                     | O(1)                       | Yes — direct roots lookup                                |
| `self.node synthId` (with parseParent) | O(depth)                   | Via parent's memoized children                           |
| `self.node synthId` (no parseParent)   | O(n) first, O(depth) after | Via one index of the ids each host spawns                |
| `self.allNodes`                        | O(n)                       | Each node computed once                                  |
| `self.allNodeIds`                      | O(n)                       | Shares `allNodes`' walk — asking for both costs one walk |

**Pass a `parseParent` where ids carry their host.** A placed lookup follows the parent chain. A missing placement, even inside the fields of a placed record, can require the full domain. For the first unplaced lookup, one pass collects ordinary spawn names and a second validates them at the same origins. Both passes share a branch per host within the pass, follow the parser within their own records and enforce the builder’s declared dependencies. A placed lookup reuses those branches without asking other builders unless its dependencies require them. A placement chooses the branch before its descendants enter the index. Its parent chain must reach a root or a minted node and each parent must produce the next key. A missing or empty target blocks the full listing and unplaced reads. A host can still list the children it actually produced. For example, if `backup` is placed under a nonexistent host, the lookup refuses while the real host still has `backup` in its own children. Later lookups reuse that index. The actual producer supplies the ordered children and their records separately. There is no extra discovery pass per link. The cost of computing the names themselves depends on the builders.

For example, when a builder reads `backup@db` to choose a name, place the source in the evaluation options. With a key that already carries its host, the exported parser does that directly.

```nix
let
  builder = self: id:
    if id == "db" then { "backup@db".decls.at = "nightly"; }
    else { "copy-${(self.node "backup@db").decls.at}".decls.at = id; };
  ev = genScope.eval { inherit (genScope) parseParent; } attributes roots;
in ev.get "copy-nightly" "at"
```

Here `roots` declares the builder above for hosts `db` and `web`, and the `at` attribute reads `decls.at`. The answer is `"web"`. For an opaque key such as `backup`, supply `parseParent = key: if key == "backup" then "db" else null;` instead. Place intermediate dependencies too. When a parent is missing or produces no such key, an id lookup refuses even if another host has a child with that spelling.

## Testing

```bash
nix develop ./ci --command ci              # run all tests, guarded
nix develop ./ci --command ci eval         # run one suite
nix develop ./ci --command ci eval.test-basic-root-attribute  # run one test
nix develop ./ci --command ci --tests-process  # the per-process cells, under the nix on PATH
nix flake check ./ci                       # build + run the full suite; unguarded
```

`ci` refuses when anything under a declared read root is unknown to git — any extension or name,
`_`-prefixed included — and the remedy is `git add` or a move. The bare `nix-unit --flake ./ci#tests`
and `nix flake check ./ci` are unguarded: they read a git-filtered copy of the tree, so an untracked
cell is silently absent and the run stays green.

Requires nix-unit. **1754 tests across 98 suites** (84 suite files under `ci/tests/`; 28 further entries sit in `ci/tests/_fixtures/` — 27 fixture files and one directory, `purity-walk` — which the tree importer does not import: they contribute no suite, so every suite comes from the files outside that directory). The evaluator's: `eval`, `eval-debug`, `eval-debug-trace`, `eval-warm`, `build-nodes`, `edges-channel` for a node's two channels — the caller's `decls` returned exactly as written, a caller key `__edges` included, and the edge index on the record's `labelledEdges`, every label and the declared target order kept, beside the visible traversal a boundary mark withholds from, an unrelated node's error never reached, the spawn handle serving a host's index while a builder forging one is refused, `subtypeOf` reading a record's fields off `decls` alone, a caller `__edges` among them, and a non-set `decls` refused catchably where it is read, `non-set-decls` for a node's `decls` that is not an attribute set — refused by name, catchably, for all eight non-set kinds wherever the library interprets it (`mkRoots`' entry and its formal, the spawn handle, `nodeData`, either `subtypeOf` record) and never before it is read, an unread bad sibling changing no answer, an absent field reading as `{ }` at every reader, and a raw read returning a hand-built record as built, `context-node-id` for a node identifier carrying store-path string context — every table keyed by the identifier's text, every record and answer keeping the identifier as written, `vertex-order`, `grown-placement` for placed descendants of grown nodes, `armed-claims` for dependency checks during name discovery, `partial-placement` for reads through placed records, `claims-domain` for unplaced reads during name construction, `one-id-two-hosts` for one spawned id under two hosts — the advice its refusal gives, the programs that are no clash and the reads that cannot see one — `graph`, `grammar-renames` for the scope graph's names — `mkRoots`, `nodesByKind`, `collectByKind`, the evaluated scope's `nodesOfKind`, a node record's `kind` and a graph record's `nodes` — with the prior names absent, the 21 algebraic-graph constructors under `graph` and none of them at top level, `types` refused at `mkRoots`' closed door and a non-string node refused at every constructor, `hoag`, `circular`, `circular-nta`, `quotient-accessor` for the quotient carrier's two demand forms and the channels that carry its tag, `quotient-in-place` for the quotient test the evaluator writes in place at eight sites — the one spelling and its site count pinned, each site planted misspelt in a copy of `lib/eval.nix` to name the behaviour it carries, and the readers of the `nta` channel alone shown to need no copy, `child-selection`, `child-order` for children's production order — a list builder or selection read back in its order through every ordered query, an attribute set in its names', a host's producers in blocks, and `get`, `getNta` and `getTraced` answering the identity-keyed map, `scc-round`, `spawned-visibility`, `spawn-key-contract` for the spawn channel's produced-key contract — a spawned key colliding with an already-registered node or with a sibling spawn on the same host, both catchable, an id-less child stamped with its key and a child whose `id` disagrees with its key refused catchably, beside the live control that a non-colliding spawn still mints, `contained-as` for the containment label answered by the query on every containment edge — a spawned child's entry label, an `nta` child's NTA name decided by product membership (a candidate group's member included, an `nta`-shaped spawned key and a registered root in the `nta` image answered as `node` answers them), a root's `mkRoots` label and null beside it, each evaluation its own scope's label, no record carrying a published field, the label-keyed spawn form's order and refusal booleans, `nta` for the recursive NTA channel beside it — same-kind growth, a key set read off an evaluated value, interleaved families, the seed as a list of addresses into the host's evaluated definitions, and the identifier minted from the host's coordinates, `nta-on-demand` for a kind's on-demand `nta` families — absent from every enumerating read, a node by identifier and through `getNta` at any depth, beside an enumerable control and the declaration's own refusal, `nta-candidates` for a candidate group (`mkCandidates`) — a complete one enumerating as a closed group, an incomplete one answering its member by key while refusing a key it does not hold and every enumeration, beside a closed sibling group still answering, `get`'s raw channel presenting a complete group as its members' key set and refusing an incomplete one, and the exported marker pinned to the tag `mkCandidates` stamps, `collection-attr`, `gather-marks` for the `"children"` and `"siblings"` gathers honouring boundary marks — every mark at a child must admit `parent`, an asker whose marks refuse it gathers no sibling, the listings and a raw gather unchanged, an undeclared `marks` and a listed child whose `.parent` disagrees refused, and the gather agreeing with an inbound `parent` resolution, `neron-traverse`, `walks-through-resolve` for the four collection walks as resolutions — a boundary mark withholding through each as through `inherit'`, every walk equal to its `resolve` reference, a store-context id and label answering, and `"neron"` gathering each reachable scope once in `<p` order, `queries`, `query`, `resolve`, `regex` for the engine `calculus` reads — the derivative space kept canonical (alternation commutes, associates and is idempotent; a star of a star collapses), the default length cap refusing before the uncatchable abort, and `calculus` for the one resolution calculus — the two cycle laws by mode, the boundary-mark floor and its narrowing, the lifted-label reservation, warm freshness, every row of its refusal table beside an unplanted twin that answers, each answer the retired surfaces give differently, counted against a frozen copy of them, and the converse — the retired `queryReverse`'s answers reproduced, the marks read at the authored source, and `parent`'s converse walked under D9, `reach-census` for premise P14's reach census — every label the lift carries, read off the lifted record, reached by a one-letter resolution and by no caller predicate, `lazy-shadowing` for resolution staying lazy in the data it shadows under a declared `group` — a throwing ancestor overridden below never forced, nor its edges, marks or `parent` field, gen-scope's own `config-cascade` example over that fixture, and `group` agreeing with the strict `groupBy` on every read of a generated population and unmoved by throwing spines planted on every scope it shadows, `relations`, `specificity`, `subtype`, `ambiguity`, `custom-edges`, `wf-policy`, `structural`, `structural-edges`, `codomain-read-guard` for the read seam's coverage condition — `self.get` and `self.getRepresentative` refused across an undeclared edge, a structural one included, on the ordinary path, both circular ascents and an armed `evalWarm`'s recomputed node, beside the declared, self-read and unarmed controls and the validators agreeing with the seams, `codomain-seam-guard` for the `self.node` acquisition seam beside it, `codomain-closed-reader` for the closed reader an armed body is handed — a field planted on a copy of the evaluator absent from it while an unarmed body sees it, `getHostAt` handing out the authored record rather than its wrapper, the published `children` and `nodesByKind` answering a fully declared read while refusing an undeclared one, and every route to another node through the reader — the seven kept names, the fifteen tombstones, a child's cache at depths one and three — read cold, warm after its target's edit and fresh cold under the empty and the declared relation, `reader-delegation` for a reader handed out as a value — producer-bounded delegation: a consumer declaring only the producer reads the producer's declared target directly, through one and two forwarding hops whose consumers declare neither the producer nor the target, from a child record or list and through a returned closure, while the producer's undeclared target, the consumer's own undeclared read and every route under the empty relation are refused, `identifier-doors` for the doors that take a node identifier still answering on one, `door-checks` for every door's checks over the door table `ci/doors.nix` (an unknown option, a missing field or a non-set argument refused catchably, an extra record field admitted, an option given on a guarded record refused, each contract published as data, and a non-default option reaching the partial application), and the six `plane-*` suites. The engine's: `engine-program`, `engine-least-model`, `engine-well-founded`, `engine-door`, `engine-why-model`, and `interpretation` for the prior-verdicts parameter. Staged minting's: `minting`, `argument-binding` for the K1 constructor's preimage keys, plus `stratify`, `stratify-non-refusals` and `stratum-aggregation` for the driver it runs on, and `ascent` for the bounded-ascent driver's own contract — the three things it does that its caller cannot do for it, and the one thing it deliberately does not. `entry` covers the standalone root entry — the plain-import path no other suite reaches. `repl` covers the harness `repl` command's entry, `ci/repl.nix`, which likewise nothing else reaches: that it loads, and loads exactly the library surface plus `lib` and `genScope`. Nine further suites cover the fold vocabulary and the kind cascade. `folds` covers what each fold is defined over and what it refuses when handed something else; `folds-quotient` covers the three `==`-collapsing folds, `same`, `set` and `mergeAttrsDeep`, their values, their laws and the store contexts their collapses keep; `dedup` (the suite `ci/tests/cascade-dedup.nix` declares, which is why its name carries no prefix) covers grouping as a pure function of a claim's own fields, fragments reaching a fold in pinned schedule order, and a singleton group still passing through. The seven `cascade-*`: `cascade-kinds` covers the registry — what the measure is, what registration refuses, and in what ORDER; `cascade-claims` covers the run — what a resolver is handed, what the constructor refuses and when, and what the result says about things that produced nothing; `cascade-termination` covers quiescence, a `below` relation of depth `d` resolving in exactly `d+1` strata, and the refusal chain guarding emission as well as intake; `cascade-determinism` covers purity — repeated evaluation byte-identical, claim order significant, and no value manufactured by the engine; `cascade-provenance` covers the trace — every parent chain reaching a root, every artifact mapping to a contributing path, and the global order being stratum-major rather than path-lexicographic; `cascade-helpers` covers the consumer side of the published wiring and the splice a caller assembles from it; and `cascade-instance-k8s` is the end-to-end golden, the only suite that reads the composite stratum's own artifacts. `registry-admission` covers the door in front of all of them — that the evaluator and the constructor admit only a registry `mkKinds` built, and that refusing one yields a VALUE the caller can act on where the state it replaced was an uncatchable abort `tryEval` does not contain; `kind-value` covers the gen-schema kind value a kind carries and every node of it carries — the node record unchanged in a scope whose kinds declare none, a spawned child stamped with its produced kind's value, and a merged registry admitted when its records under one name carry one value — decided by the mark, then at an equal mark by the sealed subjects. `fold-equations` covers the cold fold's seal, its entry-time forcing of the schedule and its collision guard; `dependency-union` covers the relation a reuse layer reads off that seal's accessor — the union, its normalization and its direction; `growth-unit-relation` covers registered parent-to-child edges, grown children depending on their hosts, and on-demand sources inheriting external reads through their hosts and listed siblings. On-demand nodes stay outside the reuse list. Declared reads within a listed unit remain acyclic. The tests also cover a host reading a reader of its child and the two-cycle when an on-demand source declares its own unlisted child. `declared-relation-contract` covers the input type of the three entries that take a declared relation, including the third state `eval`'s formal and `evalWarm`'s option carry and `foldEquations`' total one cannot express; `thunk-boundary` covers that relation's registration force reaching the relation and nothing beside it — a node-content, a user-config-shaped and a delivery-class throw each folding green in both declared forms, beside the same throw in an edge-list entry refused at registration and the throw reachable from the fold's own context; `merge-surface` covers the refusing fold — over the real module record of `lib/modules.nix`, where it holds `lib/default.nix`'s literal surface equal to the fold name for name and every module's name set unmoved with the library formals bound to throws, and over module sets it builds itself for the refusal, since the real module set has no duplicate to refuse. Three suites bind an artifact rather than the library: `gen-ci-examples`, generated by gen-harness from `ci/tests/examples.nix`, forces every example under `examples/` against THIS tree rather than against the example's own lock, which is how the corpus drifted 137 commits behind unseen, and lists `nest-traits` and `sql-schema` as excluded by name pending the rewire of their example wiring; `bench-denotation` ties each bench header's denotation claim to the constructor that bench measures, since that sentence is copied when the next bench is written and arrives naming the previous one; and `readme-figures` binds this section's own counts and suite names to the planes, which is why the figures above are re-derived on every gate rather than re-typed. `counted-runs` binds the evaluations under `ci/` that read the evaluator's statistics — the process plane's counted cells and the benches — to gen-harness's serial options: every counted evaluation carries them, and no other evaluation does. The `purity` suite asserts the library source never touches `nixpkgs.lib`, enforcing the Class B nixpkgs-lib-free invariant — and asserts the instrument that says so, since a scan reports "clean" just as loudly when it is dead: the detector is exercised over the real source list with a planted tether appended; the source list is pinned along both of its axes, membership as a written-down label list rather than as a count and content against a token the library really carries at the labels where it really occurs; a residual content floor checks for empty reads of the four files without the prelude token (graph, indexed, safe-route and traversal-names); the comment strip's own premise is asserted over the raw text rather than assumed, since cutting each line at its first `#` removes live code wherever that `#` stands inside a string literal and the loss is otherwise silent, with a live control proving the predicate discriminates and an exact list of the two single-line separator literals in the route decoder, so an additional indented string fails the check; and the recursive descent is run against a fixture tree nested on purpose, `lib/` being flat.

A cell whose subject is a refusal **message** cannot live under `flake.tests`: the batch asserter behind `checks.default` quantifies over that option and forces every `expr` unconditionally, so a throwing one crashes the gate instead of failing a cell. Those cells have their own output — **711 tests across 47 suites** (the 40 `*-refusals` suites, `argument-binding-refusals` through `why-model-refusals`, plus `nta-cursor` for a misplaced terminal, an empty path and a non-string step, `assembly-refusal`, `build-nodes-reserved-labels` — each reserved label named with the relation or syntax that owns it, `door-checks` — each door's refusals pinned to the byte, naming the door — `lazy-shadowing` — what must still be forced under a declared `group`, the strict key forcing a shadowed scope's edges, and a parent cycle the selection walks refused under `group` — `quotient-in-place` — the two sites that decide the refusal, with separate controls for plain and candidate children — and `walks-through-resolve` — a parent cycle refused by each chain walk, the retired `_visited` refused by name, a label that is not a string refused at `followEdge`, and the one-hop reads refusing where `resolve` refuses: an undeclared `marks` floor at each of the five, a malformed edge list, and the reserved letters `_` and `$`; and the `"children"` and `"siblings"` gathers refusing an undeclared `marks` at a host, a leaf and a root, and a listed child whose `.parent` is another node or none), the figure being what `nix-unit --flake ./ci#testsError` reports, which is also how the output is run. Both minting refusals are asserted there — each of the unresolved-relatum causes and the merge conflict against its own message text, anchored end to end rather than checked for being non-empty, so neither cell can be satisfied by the other's refusal.

**Two things the suite structurally cannot host**, and both are read off exit codes instead:

```bash
./ci/bench/engine-ceiling.sh    # the abort controls, both signatures, and the refusals
./ci/bench/cost-classes.sh      # the cost curve the acceptance bound derives from
```

A stack overflow is an abort rather than a throw, so `tryEval` does not contain one and no in-language assertion can observe it — and a throw's *message* is discarded by `tryEval`. `engine-ceiling.sh` reports `INVALID` when a signature fails to fire, because a green row from an evaluation that could not have observed an abort is not a pass.

## Theoretical Foundations

| Paper                                                                                     | Relationship                          | Used for                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            |
| ----------------------------------------------------------------------------------------- | ------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Vogt et al. (1989) "Higher-order attribute grammars"                                      | **Implements**                        | Dynamic node synthesis via `derived-children` as a non-terminal attribute (§2.4), declared on the kind it expands from — the one channel that grows the node set, which is what makes the produced symbol the grammar's rather than a runtime choice                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                |
| Hedin (2000) "Reference attributed grammars"                                              | **Implements**                        | Import edges as reference attributes; cross-node attribute access via computed scope references                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     |
| Hedin & Magnusson (2003) "JastAdd"                                                        | **Informed by**                       | Demand-driven evaluation pattern; aspect-oriented attribute extension model                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         |
| Neron et al. (2015) "A theory of name resolution"                                         | **Implements**                        | Scope graph construction, resolution calculus (`resolve` under the `neron` preset), D < I < P specificity ordering (Fig. 2), well-formedness of paths (§2.4), acyclic resolution paths (seen scopes, Fig. 19's S), shadowing (§5 Def. 1)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            |
| van Antwerpen et al. (2018) "Scopes as types"                                             | **Partial**                           | Custom edge labels via `edgeGraphs`/`followEdge`, coarse-grained visibility (boolean shadowing flags); Statix-style constraint patterns (partial: custom labeled edges via `edgeGraphs`, single `decls` relation per node); record subtyping (`subtypeOf`, §2.3 Fig. 4), extended to records that refer to themselves                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               |
| Mokhov (2017) "Algebraic graphs with class"                                               | **Implements**                        | All four graph construction primitives (`empty`/`node`/`overlay`/`connect`, under `graph`) and derived constructors (`star`/`path`/`clique`/`tree`/etc.) from §2.1-§5.1                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             |
| Söderberg & Hedin (2013) "Circular higher-order reference attribute grammars"             | **Implements**                        | `circular`'s declared carrier — the bounded-height lattice, the monotone semantic function and the bottom value, §4.1 printed 311, the condition stated at §2.4 printed 305. The three terms are what the combinator requires and what its derived `h + 1` bound rests on                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           |
| Sloane et al. (2010) "Kiama: AG embedding"                                                | **Implements**                        | `CachedAttribute` pattern realized as `_eval` co-located cache, for a NON-PARAMETERIZED attribute. ★ **The retired `paramAttr` did NOT realize `CachedAttribute`, its citation of this paper's §3 was itself wrong, and both corrections are recorded rather than quietly dropped:** §3 states no per-parameter caching requirement — that is Sloane (2009), footnote 3, this library's mis-citation named the wrong paper. `paramAttr` was a bare eta-expansion (`f: self: id: param: f self id param`), so the co-located cache memoized the CLOSURE it returned once per node, never an application of it — a repeated call with the same argument recomputed the body (measured: a `builtins.trace` in the step fired on every application, including a repeated identical one, against a plain attribute read twice through the same public surface, which traced once). The combinator is retired (`#### Retired: paramAttr` above, which states the per-parameter cache it never built). ★ **`circular` is no longer claimed from this paper's §2.2 and the correction is recorded rather than quietly applied:** Sloane 2010 states no soundness condition anywhere, and its §2.2 is *Variable liveness* — an example, not a condition. What gen-scope really inherited from it was the SIGNATURE, `circular (init : U) (f : T => U)` from the API table printed 211, bare `init` included; the condition was never in the cited section to inherit, and the citation travelled with the shape. The combinator's own row above now carries the conditions at the primary that states them, and the signature moved with them. ★ **Collection attributes are struck from this row and are claimed from Sloane nowhere else:** §7 is *Conclusion and Future Work*, and its whole content on them is Kiama's own future work — "we are adding collection attributes [4,15]" — so there is no mechanism there to implement. The mechanism paper it defers to, [15] Magnusson, Ekman & Hedin, *Extending attribute grammars with collection attributes*, is **not held by this project**, so nothing here may claim it either. What the library built is a gather, and `collectionAttr` says so on its own terms |
| Radul & Sussman (2009) "Art of the propagator"                                            | **Informed by**                       | Monotonic convergence concept for `circular` attribute iteration; cells accepting information from multiple sources as design influence on scope graph merging                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      |
| Van Wyk et al. (2010) "Silver: extensible AG"                                             | **Informed by**                       | Forwarding concept (productions defining default attribute values via translation); collection attributes with fold operators as design influence on `collectionAttr`                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               |
| Mokhov et al. (2018) "Build systems a la carte"                                           | **Informed by**                       | Demand-driven evaluation as suspending scheduler (§4.1); Nix's lazy evaluation recognized as the scheduling mechanism — we do not build a scheduler, Nix is the scheduler                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           |
| Van Gelder, Ross & Schlipf (1991) "The well-founded semantics for general logic programs" | **Implements**                        | The well-founded partial model at the ATOM level; `UNDEFINED` as a named third verdict for contested atoms; totality on locally stratified programs                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 |
| Van Gelder (1993) "The alternating fixpoint of logic programs with negation"              | **Implements**, attribution UNCHECKED | The construction: `S(J) = lfp T_{P/J}` antimonotone, `S²` monotone, `W⁺ = lfp(S²)` from ∅, `S(W⁺)` the true-or-undefined set. The construction is what the code computes and the suites pin; what is unchecked is the attribution, since this project holds Van Gelder, Ross & Schlipf (1991) and not this paper — and the 1991 paper does not contain the alternating fixpoint, it cites it as separate work (see below)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           |
| Gelfond & Lifschitz (1988) "The stable model semantics for logic programming"             | **Partial**                           | The reduct `P/J` the alternating fixpoint iterates over. Stable-model EXISTENCE as the refusal oracle is adopted as the companion criterion and is **not built here** — no construction in this library decides it                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  |
| Apt, Blair & Walker (1988) "Towards a theory of declarative knowledge"                    | **Informed by**                       | Five uses at one label. For the engine: why the third value is needed at all — the stratified semantics admits positive cycles and leaves a cycle through a negative edge without a meaning. For [staged minting](#staged-minting): the standard model of a stratified program is built one stratum at a time, each closed before the next begins, and a minting pass is that stratum — which is what makes a cycle among minted nodes inexpressible rather than detected; the correspondence taken there is the closure of earlier strata, not the per-stratum fixpoint iteration. For [the demand cascade](#the-demand-cascade): completeness alone — that construction has no negation anywhere, so the strictly-lower indexing of Definition 3, which governs the negative case, is deliberately not imposed on it. For [the fold vocabulary](#the-fold-vocabulary): the same completeness, as the CALLER's precondition, which no fold enforces. For [the stratification driver](#the-stratification-driver): the stratum-by-stratum model as what its loop guarantees and the whole of what it guarantees                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     |
| van Emden & Kowalski (1976) "The semantics of predicate logic as a programming language"  | **Implements**, attribution UNCHECKED | `T_P` and its least fixpoint as the meaning of a definite program — what both `leastModel` arms compute over the reduct. The operator and its least fixpoint are standard and the code computes them; the attribution to this paper is not checked against a held copy (see below)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  |
| Acar, Blelloch & Harper (2002) "Adaptive functional programming"                          | **Informed by**                       | Warm-cache incremental re-evaluation (`evalWarm`): reusing clean prior results and recomputing only dirty nodes, which is this paper's **change propagation** over its time-stamped trace. `ctx.trace.<id>.deps` is that read structure, DERIVED from the graph's edge set rather than declared beside the rule. ★ The row used to cite the 2006 journal edition and to call that structure a *dynamic dependence graph*; the edition this project holds is the 2002 conference paper, and it does not use that phrase — `pdftotext` over the held PDF reports `dynamic dependence graph` **0** times against `change propagation` **35** and `time stamp` **42** in the same run. The claim is stated in the held edition's own vocabulary rather than the later one's                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             |

★ **What the table does not list is a claim too, so it is stated rather than left to be inferred.** A table of papers reads as the whole account of where a library's ideas come from, and two constructions here are deliberately absent from it. **The termination arguments** — the cascade's `maxDepth + 1` round bound and the stratification driver's schedule bound — rest on the well-ordering of ℕ, which is classical mathematics implementing nobody's result; no row exists because no paper is being drawn on. **The fold vocabulary** — which operators exist, their shared `key: [ { site; value; } ]: v` shape, the refuse-by-name discipline — is original to gen: the fold-algebra literature a construction of this shape would be expected to cite (catamorphisms and the Bird–Meertens formalism, Meijer's banana/lens calculus, Hutton's universality-of-fold treatment) is not held by this project, so nothing was available to verify a citation against and none is written. Both statements are falsifiable: a primary that derives a schedule from a registry's own relation, or one this vocabulary turns out to instantiate, belongs in the table.

★ **Citations this project cannot check, listed because an unmarked citation reads as a checked one.** A row above carrying *attribution UNCHECKED* names a paper this project does not hold, so nothing here has been read against the source; the construction each row describes is pinned by the suites regardless, and it is the attribution alone that is open. Measured over the archive's holdings by filename, one run: `emden|kowalski` ⇒ **0**, `tarjan` ⇒ **0**, `fleischer|hendrickson|pinar` ⇒ **0**, `cheney|chiticariu` ⇒ **0**, `karvounarakis|tannen` ⇒ **0**, with `gelder-199[0-9]` ⇒ **1** and `acar-200[0-9]` ⇒ **1** landing on the 1991 and 2002 papers rather than the 1993 and 2006 ones the text used to cite. Live controls in the same run: `apt-1988`, `gelfond-1988`, `vanwyk-2010`, `vogt-1989` ⇒ **1** each, a nonsense name ⇒ **0**. Two consequences were taken rather than noted: the SCC/condensation row was **struck**, because this library consumes gen-graph's published partition front door and implements neither algorithm — a paper it does not run does not belong among its foundations; and the provenance rows below say in place that they name their sources rather than cite checked ones.
