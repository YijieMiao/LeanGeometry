import CurveLevi
import CurveLeviClient
import FlatDescent
import FlatDescentClient
import DiscSchwarz
import DiscDescent
import DiscDescentClient
import ProductForms
import ProductRicci
import ProductFormsClient
import ProductVolume
import ProductVolumeClient
import Mathlib.Util.AssertNoSorry

/-! # Check local potential, descent and product proofs, private helpers and clients -/

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut modules : Nat := 0
  let names := [`CurveLevi, `CurveLeviClient, `FlatDescent, `FlatDescentClient, `DiscSchwarz, `DiscDescent, `DiscDescentClient, `ProductForms, `ProductRicci, `ProductFormsClient, `ProductVolume, `ProductVolumeClient]
  for origin in env.header.moduleNames, data in env.header.moduleData do
    unless names.contains origin do continue
    if data.constNames.isEmpty then throwError "No declarations in {origin}"
    modules := modules + 1
    total := total + data.constNames.size
    logInfo m!"MODULE {origin} {data.constNames.size}"
    for name in data.constNames do
      for ax in ← liftCoreM (Lean.collectAxioms name) do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} at {name}"
      let id := mkIdent name
      elabCommand (← `(assert_no_sorry $id:ident))
      elabCommand (← `(#print axioms $id:ident))
  unless modules == names.length do throwError "Missing audit inputs"
  logInfo m!"Audited {total} declarations in {modules} modules."
