# The one reader of a node's boundary marks (ADR-0026), shared by the resolution calculus and the
# resolver's "children" and "siblings" gathers, so a gather and a resolution cannot disagree about an
# edge. Internal: `calculus.nix` and `resolve.nix` each import it in their own `let`, so neither the
# module record nor the published surface carries these names, and no module pays for it at load.
#
# The `let` binds exactly the five readers and every other name is read where it is used, so the first
# use allocates five closures and nothing else.
{ key, structural }:
let
  # A mark is read for `admits` wherever an edge is classified; its `name` only by `withheld`.
  markAt =
    id: what: m:
    if !(builtins.isAttrs m) || !(m ? admits) then
      throw "gen-scope.resolve: the ${what} of node ${key.renderId id} carry ${
        if builtins.isAttrs m then "a mark with no admits" else "a ${builtins.typeOf m}"
      }, not a mark { name; admits; }"
    else
      m
      // {
        admits =
          key.callableAt "resolve" "a mark's admits (${what} of node ${key.renderId id})" "a bool"
            m.admits;
      };
  marksOf =
    id: what: ms:
    if builtins.isList ms then
      map (markAt id what) ms
    else
      throw "gen-scope.resolve: the ${what} of node ${key.renderId id} is a ${builtins.typeOf ms}, not a list of marks { name; admits; }";
  admitsLetter =
    id: l: m:
    let
      r = m.admits l;
    in
    if builtins.isBool r then
      r
    else
      key.badResult "resolve" "a mark's admits"
        "at node ${key.renderId id} on the label ${builtins.toJSON l}"
        "a bool"
        r;

  # `nodeMarks self id` is the node's declared marks, checked; `admitsEdge self src l` is the verdict
  # on ONE edge with letter `l` authored at `src`: followed only if EVERY mark there admits it (an
  # empty list is open).
  nodeMarks =
    self: id: marksOf id "`${structural.markAttribute}`" (self.get id structural.markAttribute);
  admitsEdge =
    self: src: l:
    builtins.all (admitsLetter src l) (nodeMarks self src);
in
{
  inherit
    marksOf
    admitsLetter
    nodeMarks
    admitsEdge
    ;
}
