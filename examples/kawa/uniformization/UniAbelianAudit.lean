import UniAbelianDisk
import UniAbelianDiskClient
import UniAbelianCover
import UniAbelianCoverClient
import UniAbelianTorus
import UniAbelianTorusClient
import UniAbelianPath
import UniAbelianPathClient
import UniSphereTopology
import UniSphereTopologyClient
import Mathlib.Util.AssertNoSorry

/-! # Check genus zero and one covering proofs, private helpers and clients -/

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut modules : Nat := 0
  let names := [`UniAbelianDisk, `UniAbelianDiskClient, `UniAbelianCover, `UniAbelianCoverClient, `UniAbelianTorus, `UniAbelianTorusClient, `UniAbelianPath, `UniAbelianPathClient, `UniSphereTopology, `UniSphereTopologyClient]
  for origin in env.header.moduleNames, data in env.header.moduleData do
    unless names.contains origin do continue
    if data.constNames.isEmpty && !(origin.toString.endsWith "Client") then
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
