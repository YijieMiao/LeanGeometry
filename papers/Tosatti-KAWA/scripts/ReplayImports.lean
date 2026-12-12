/-
Run from the Lake package after building the requested modules.
  LEAN_NUM_THREADS=1 lake env lean --run scripts/ReplayImports.lean LeanWorkspace.KAWA KAWANegative

The roots default to LeanWorkspace.KAWA and KAWANegative. To include the
Qin bridge, run from QinBridge with all three explicit roots
LeanWorkspace.KAWA KAWANegative KawaQin. Additional compiled roots may be supplied.
The selected dependencies are read from compiled module headers, including
private imports. Lean and Mathlib are imported once. Proof declarations in
the project and the selected DifferentialGeometry closure are replayed into
that environment with Lean's own kernel, using the API of LeanChecker.lean.
To run this in two independent passes, first supply the explicit DifferentialGeometry
roots, then use --project-only and the three local roots. The second pass imports
Qin and checks all transitive axioms of the replayed local declarations.
-/
import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

open Lean

namespace ImportAudit

structure Modules where
  seen : Std.HashSet Name := {}
  inputs : Std.HashSet Name := {}
  ordered : Array (Name × ModuleData) := #[]

def selected (withQin : Bool) (roots : Array Name) (m : Name) : Bool :=
  (`LeanWorkspace.KAWA).isPrefixOf m || (`KAWANegative).isPrefixOf m ||
    (`KawaQin).isPrefixOf m || (withQin && (`DifferentialGeometry).isPrefixOf m) ||
    roots.any (fun r ↦ r.isPrefixOf m)

private def readFullModule (m : Name) : IO ModuleData := do
  let obj ← findOLean m
  let server := OLeanLevel.server.adjustFileName obj
  let priv := OLeanLevel.private.adjustFileName obj
  let mut files := #[obj]
  let hasServer ← server.pathExists
  let hasPrivate ← priv.pathExists
  if hasServer then files := files.push server
  if hasPrivate then files := files.push priv
  let parts ← readModuleDataParts files
  let some (data, _) := parts.back? | throw (IO.userError s!"No data for {m}")
  if data.isModule && !(hasServer && hasPrivate) then
    throw (IO.userError s!"Missing server or private companion for {m}")
  unless data.constNames.size == data.constants.size do
    throw (IO.userError s!"Mismatched declaration arrays in {m}")
  return data

partial def visit (withQin : Bool) (roots : Array Name) (m : Name) (s : Modules) : IO Modules := do
  if s.seen.contains m then return s
  if !selected withQin roots m then return {s with inputs := s.inputs.insert m}
  let mut s := {s with seen := s.seen.insert m}
  let data ← readFullModule m
  for dep in data.imports do
    s ← visit withQin roots dep.module s
  return {s with ordered := s.ordered.push (m, data)}

def checkClosure (k : Kernel.Environment) (roots : Array Name) : IO Unit := do
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axs : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := k.find? n | throw (IO.userError s!"Unresolved dependency {n}")
    if ci.isAxiom then
      axs := axs.insert n
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw (IO.userError s!"Unexpected axiom {n}")
    for d in ci.getUsedConstantsAsSet do pending := pending.push d
  IO.println s!"Checked {roots.size} roots, {seen.size} transitive constants, axioms {axs.toList}"

def audit (withQin : Bool) (roots : Array Name) : IO Unit := do
  initSearchPath (← findSysroot)
  let plan ← roots.foldlM (fun s m ↦ visit withQin roots m s) ({} : Modules)
  let imports := plan.inputs.toArray.map (fun n ↦ ({module := n} : Import))
  let count := fun (pkg : Name) ↦ (plan.ordered.filter fun (n, _) ↦ pkg.isPrefixOf n).size
  IO.println s!"Roots {roots}"
  IO.println s!"Selected modules {plan.ordered.size}"
  for pkg in [`LeanWorkspace.KAWA, `KAWANegative, `KawaQin, `DifferentialGeometry] do
    IO.println s!"{pkg} modules {count pkg}"
  (← IO.getStdout).flush
  let base ← importModules imports {} 0
  for m in base.header.moduleNames do
    if selected withQin roots m then throw (IO.userError s!"Base already contains selected module {m}")
  let mut kernel := base.toKernelEnv
  let mut decls := #[]
  let mut nThms := 0
  let mut nMods := 0
  let mut nUnsafe := 0
  let mut nPartial := 0
  for (m, data) in plan.ordered do
    let mut consts : Std.HashMap Name ConstantInfo := {}
    for name in data.constNames, ci in data.constants do
      unless name == ci.name do throw (IO.userError s!"Name mismatch in {m} at {name}")
      if ci.isAxiom then throw (IO.userError s!"New axiom {name} in {m}")
      consts := consts.insert name ci
      if ci.isUnsafe then
        IO.println s!"Not replayed (unsafe): {m} / {name}"
        nUnsafe := nUnsafe + 1
      else if ci.isPartial then
        IO.println s!"Not replayed (partial): {m} / {name}"
        nPartial := nPartial + 1
      else
        decls := decls.push name
        if ci.isTheorem then nThms := nThms + 1
    try
      kernel ← kernel.replay consts
    catch err =>
      throw (IO.userError s!"Kernel replay failed for {m} with {err}")
    nMods := nMods + 1
    if nMods % 10 == 0 || nMods == plan.ordered.size then
      IO.println s!"Replayed {nMods}/{plan.ordered.size} through {m}"
      (← IO.getStdout).flush
  IO.println s!"{decls.size} safe declarations including {nThms} theorems."
  IO.println s!"Excluded by Lean replay semantics: unsafe {nUnsafe}, partial {nPartial}."
  if decls.isEmpty then throw (IO.userError "No declarations found")
  checkClosure kernel decls

end ImportAudit

def main (args : List String) : IO Unit := do
  let withQin := !(args.contains "--project-only")
  let args := args.filter (· != "--project-only")
  let roots := if args.isEmpty then #[`LeanWorkspace.KAWA, `KAWANegative] else args.toArray.map String.toName
  ImportAudit.audit withQin roots
