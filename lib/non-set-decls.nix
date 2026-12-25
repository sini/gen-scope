# A NODE'S `decls` THAT IS NOT AN ATTRIBUTE SET, REFUSED BY THE READER THAT DEMANDED IT (pn626).
# One message, several readers: `mkRoots` (an entry, and the `decls` formal itself when `id` is null) and
# the evaluator's readers of a served record. It names the TYPE and never the value: rendering a
# function is itself an abort no caller can catch. Takes no argument, like `string-argument.nix`.
who: id: v:
let
  t = builtins.typeOf v;
  a = if t == "int" then "an" else "a";
in
if id == null then
  "gen-scope.${who}: `decls` must be an attribute set mapping each node id to its declarations, not ${a} ${t}."
else
  "gen-scope.${who}: `decls` gives node '${id}' ${a} ${t}, not an attribute set. A node's declarations are an attribute set of named fields: `decls` maps each node id to one. Put the value under a field name."
