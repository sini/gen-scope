# The definition site of a built record's `kinds`: where the `carry-kinds.nix` literal defines it.
# `requireScope` compares a record's `kinds` position against this value (`require-scope.nix`).
#
# A FILE, NOT A BINDING: `import` evaluates a file once per evaluator and memoises its value, so the
# position is computed the first time a door reads it and shared by every later read, and nothing is
# allocated for it while the library loads or while a scope with no registry is evaluated.
builtins.unsafeGetAttrPos "kinds" (import ./carry-kinds.nix null)
