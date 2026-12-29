import RealSecond
import RealSecondCompact
import RealSecondDimension
import RealSecondClient
import Mathlib.Util.AssertNoSorry

/-! # Transitive checks including private lemmas of the real Hessian conversion -/

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for origin in env.header.moduleNames, data in env.header.moduleData do
    unless [`RealSecond, `RealSecondCompact, `RealSecondDimension, `RealSecondClient].contains origin do continue
    if data.constNames.isEmpty then throwError "No declarations in {origin}"
    modules := modules + 1
    count := count + data.constNames.size
    logInfo m!"MODULE {origin} {data.constNames.size}"
    for name in data.constNames do
      let used ← liftCoreM (Lean.collectAxioms name)
      for ax in used do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} at {name}"
      let id := mkIdent name
      elabCommand (← `(assert_no_sorry $id:ident))
      elabCommand (← `(#print axioms $id:ident))
  unless modules == 4 do throwError "Missing audit inputs"
  logInfo m!"Audited {count} declarations in {modules} modules."
