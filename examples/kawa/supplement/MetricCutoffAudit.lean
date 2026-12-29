import MetricCutoff
import MetricCutoffClient
import FrozenEndpoint
import FrozenClient
import PerturbedHeat
import PerturbedClient
import LocalHeat
import LocalHeatClient
import ComplexSymbol
import ComplexSymbolClient
import ChartCoefficients
import ChartCoefficientsClient
import ChartCorrection
import ChartCorrectionClient
import CutoffError
import CutoffErrorClient
import ChartSource
import ChartSourceClient
import Mathlib.Util.AssertNoSorry

/-!
# Transitive audit of the standalone Kähler heat proofs and clients

Use ordinary imports to load private helpers as well as public declarations.
Inspect all declarations in the local modules and all imported Qin modules.
-/

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut nLocal : Nat := 0
  let mut nChart : Nat := 0
  let mut nSource : Nat := 0
  let mut modules : Nat := 0
  for origin in env.header.moduleNames, data in env.header.moduleData do
    let own := [`MetricCutoff, `MetricCutoffClient,
      `FrozenEndpoint,
      `FrozenClient,
      `PerturbedHeat,
      `PerturbedClient,
      `LocalHeat,
      `LocalHeatClient,
      `ComplexSymbol,
      `ComplexSymbolClient,
      `ChartCoefficients,
      `ChartCoefficientsClient,
      `ChartCorrection,
      `ChartCorrectionClient,
      `CutoffError,
      `CutoffErrorClient,
      `ChartSource,
      `ChartSourceClient].contains origin
    unless own || (`DifferentialGeometry).isPrefixOf origin do continue
    if origin == `MetricCutoff then nChart := nChart + data.constNames.size
    if own then
      nLocal := nLocal + data.constNames.size
    else
      nSource := nSource + data.constNames.size
      modules := modules + 1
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
  unless nChart > 0 && nLocal > 0 && nSource > 0 && modules == 29 do throwError "Missing audit inputs"
  logInfo m!"Audited {nLocal} local declarations and {nSource} declarations in {modules} source modules."
