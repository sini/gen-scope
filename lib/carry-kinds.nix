# The one literal that defines a built record's `kinds` attribute. `mkRoots` builds the attribute
# with it (`build-nodes.nix`), and its definition site (`admitted-kinds-pos.nix`) is how
# `requireScope` recognises a registry `mkRoots` admitted (`require-scope.nix`).
#
# A FILE, NOT A BINDING: `import` memoises it, so every reader shares one value and one source
# position while neither the assembly point's `let` nor `mkRoots`' formals allocate anything for it
# when the library loads.
kinds: { inherit kinds; }
