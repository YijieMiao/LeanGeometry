import ECut
import ELeviCut
import EPatchMass
import ECutClient
import ECutSmooth
import ECutBound
import ELeviCutClient
import EPatchMassClient
import EPositivePatch
import ECutSmoothClient
import ECutBoundClient
import ESuperlevel
import EPositivePatchClient
import EBarrierPoles
import ESuperlevelClient
import EBarrierPolesClient
import ECurrentPoles
import ECurrentPolesClient
import KAWAPoles
import Mathlib.Util.AssertNoSorry

/-! # Audit the current results, including private proofs, generated dependencies and clients. -/

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let wanted : List Name := [`EBarrierPoles,
    `EBarrierPolesClient,
    `ECurrentPoles,
    `ECurrentPolesClient,
    `ECut,
    `ECutBound,
    `ECutBoundClient,
    `ECutClient,
    `ECutSmooth,
    `ECutSmoothClient,
    `ELeviCut,
    `ELeviCutClient,
    `EPatchMass,
    `EPatchMassClient,
    `EPositivePatch,
    `EPositivePatchClient,
    `ESuperlevel,
    `ESuperlevelClient,
    `KAWAPoles]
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
  logInfo m!"Audited {nLocal} declarations in {modules} current modules and {nSource} declarations in {sources} DifferentialGeometry modules."
