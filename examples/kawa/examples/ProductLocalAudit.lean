import ProductAtlas
import ProductAtlasClient
import ProductClass
import ProductCone
import ProductConeClient
import ProductSwap
import ProductSwapClient
import Mathlib.Util.AssertNoSorry

/-! # Check the product atlas, cone and symmetry, private helpers and clients -/

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut modules : Nat := 0
  let names := [`ProductAtlas, `ProductAtlasClient, `ProductClass, `ProductCone, `ProductConeClient, `ProductSwap, `ProductSwapClient]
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
