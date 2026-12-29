import RuledLevi
import RuledLeviClient
import RuledLeviPositive
import RuledLeviPositiveClient
import RuledMeasure
import RuledVolume
import RuledVolumeClient
import SurfaceChartVolume
import SurfaceChartVolumeClient
import PlaneVolume
import PlaneVolumeClient
import Mathlib.Util.AssertNoSorry

/-! # Check the local differential calculations, private helpers and client for Example 3.16 -/

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut modules : Nat := 0
  let names := [`RuledLevi, `RuledLeviClient, `RuledLeviPositive, `RuledLeviPositiveClient, `RuledMeasure, `RuledVolume, `RuledVolumeClient, `SurfaceChartVolume, `SurfaceChartVolumeClient, `PlaneVolume, `PlaneVolumeClient]
  for origin in env.header.moduleNames, data in env.header.moduleData do
    unless names.contains origin do continue
    if data.constNames.isEmpty && origin != `RuledLeviClient then
      throwError "No declarations in {origin}"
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
