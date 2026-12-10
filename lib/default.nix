{
  prelude,
  graph,
  identity,
  algebra,
}@args:
let
  modules = import ./modules.nix args;
in
{
  inherit (modules.acceptance)
    acceptanceSignal
    signalNames
    verifiedDepth
    ;
  inherit (modules.algebraicGraph)
    graph
    ;
  inherit (modules.ascent)
    ascend
    ;
  inherit (modules.mkRoots)
    mkRoots
    mintAttachmentId
    parseParent
    ;
  inherit (modules.calculus)
    labelOrder
    neron
    resolve
    wellFormed
    wfl
    ;
  inherit (modules.cascade)
    mkClaim
    mkKind
    mkKinds
    resolveClaims
    ;
  inherit (modules.engine)
    foldContributions
    provenanceFor
    solve
    ;
  inherit (modules.eval)
    decodeNta
    eval
    evalDebug
    evalWarm
    mintNtaId
    mkCandidates
    seamAcquisitionDefect
    ;
  inherit (modules.foldEquations)
    foldEquations
    ;
  inherit (modules.folds)
    folds
    ;
  inherit (modules.interface)
    coldDecision
    decisionFindings
    facadeNames
    mkDecision
    mkFacade
    ;
  inherit (modules.leastModel)
    armFor
    armNames
    forceFields
    leastModel
    leastModelRounds
    leastModelUnary
    ;
  inherit (modules.mint)
    argumentBinding
    mintStrata
    ;
  inherit (modules.program)
    mkProgram
    mkRule
    ;
  inherit (modules.queries)
    ancestors
    children
    childrenIds
    descendants
    isAncestor
    isDescendant
    nodesByKind
    parent
    siblings
    ;
  inherit (modules.resolve)
    circular
    collect
    collectByLabel
    collectByKind
    collectImports
    collectionAttr
    followEdge
    inherit'
    inheritAll
    inheritSet
    shadow
    subtypeOf
    ;
  inherit (modules.stratify)
    stratify
    ;
  inherit (modules.structural)
    childBearing
    childDepth
    edgePrefix
    flattenChildren
    resolutionalNames
    structural
    ;
  # The literal, not an `inherit` from `structural`: a literal allocates no thunk at load. The suite pins
  # it to the marker `mkCandidates` stamps (`tests/nta-candidates.nix`).
  ntaCandidatesMarker = "gen-scope/nta-candidates";
  inherit (modules.wellFounded)
    Pos
    reduct
    verdictNames
    wellFoundedModel
    ;
}
