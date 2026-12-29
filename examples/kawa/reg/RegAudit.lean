import RSubcover
import RChartIntegral
import RDensity
import RPartition
import RSheets
import RChartIntegralClient
import RDensityClient
import RJacobian
import RPiece
import RLift
import RMultiplicity
import RRegular
import RAtlas
import RResolution
import RIntrinsic
import RNef
import RNull
import RSelf
import RFlow
import RLimit
import KAWARegular
import RComparisonClient
import RFlowClient
import Mathlib.Util.AssertNoSorry

/-! # Audit the regular-part results, including private proofs, generated dependencies and clients. -/

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let wanted : List Name := [`KAWARegular,
    `RAtlas,
    `RChartIntegral,
    `RChartIntegralClient,
    `RComparisonClient,
    `RDensity,
    `RDensityClient,
    `RFlow,
    `RFlowClient,
    `RIntrinsic,
    `RJacobian,
    `RLift,
    `RLimit,
    `RMultiplicity,
    `RNef,
    `RNull,
    `RPartition,
    `RPiece,
    `RRegular,
    `RResolution,
    `RSelf,
    `RSheets,
    `RSubcover]
  let mut nLocal : Nat := 0
  let mut modules : Nat := 0
  let mut nSource : Nat := 0
  let mut sources : Nat := 0
  for origin in env.header.moduleNames, data in env.header.moduleData do
    let own := wanted.contains origin
    unless own || (`DifferentialGeometry).isPrefixOf origin do continue
    if own then
      nLocal := nLocal + data.constNames.size
      modules := modules + 1
    else
      nSource := nSource + data.constNames.size
      sources := sources + 1
    logInfo m!"MODULE {origin} {data.constNames.size}"
    for name in data.constNames do
      let used ← liftCoreM (Lean.collectAxioms name)
      for ax in used do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} at {name}"
      if own then
        let id := mkIdent name
        elabCommand (← `(assert_no_sorry $id:ident))
        elabCommand (← `(#print axioms $id:ident))
  unless modules == wanted.length && nLocal > 0 do
    throwError "Missing audit inputs"
  logInfo m!"Audited {nLocal} declarations in {modules} regular modules and {nSource} declarations in {sources} DifferentialGeometry modules."
