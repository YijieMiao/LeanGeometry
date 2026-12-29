import CTRegularRotate
import CTJensen
import CTNormalAnalytic
import CTGerms
import CTUpperTest
import CTNormalLevi
import CTNormalDensityLinear
import CTRegularKernel
import CTLogModel
import CTPatchMax
import CTNormal
import CTNormalDensity
import CTRegularOrder
import CTRegularWeak
import CTAnalyticIntegrable
import CTChartMeasure
import CTLogSmooth
import CTRegularTransition
import CTRichberg
import CTNormalExtension
import CTNormalDensityAnalytic
import CTNormalDensityClient
import CTRegularCurrent
import CTGlobalIntegrability
import CTRegularTransitionCompare
import CTRegularTransitionWeight
import CTNormalCoordinates
import CTNormalUpper
import CTNormalAnalyticClient
import CTRegularConvolution
import CTAnalyticNull
import CTRegularTransitionDescent
import CTNormalFinite
import CTBarrier
import CTRegularSequence
import CTResolvedMass
import CTNefMix
import CTRegularTransitionBoundary
import CTNormalClient
import CTRegularComplex
import CTLogFlow
import CTExterior
import CTRegularTransitionClient
import CTRegularClient
import CTGluing
import KAWANull
import CTBarrierClient
import CTExteriorClient
import CTFlowClient
import CTMassClient
import Mathlib.Util.AssertNoSorry

/-! # Audit the null locus results, including private proofs, generated dependencies and clients. -/

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let wanted : List Name := [`CTAnalyticIntegrable,
    `CTAnalyticNull,
    `CTBarrier,
    `CTBarrierClient,
    `CTChartMeasure,
    `CTExterior,
    `CTExteriorClient,
    `CTFlowClient,
    `CTGerms,
    `CTGlobalIntegrability,
    `CTGluing,
    `CTJensen,
    `CTLogFlow,
    `CTLogModel,
    `CTLogSmooth,
    `CTMassClient,
    `CTNefMix,
    `CTNormal,
    `CTNormalAnalytic,
    `CTNormalAnalyticClient,
    `CTNormalClient,
    `CTNormalCoordinates,
    `CTNormalDensity,
    `CTNormalDensityAnalytic,
    `CTNormalDensityClient,
    `CTNormalDensityLinear,
    `CTNormalExtension,
    `CTNormalFinite,
    `CTNormalLevi,
    `CTNormalUpper,
    `CTPatchMax,
    `CTRegularClient,
    `CTRegularComplex,
    `CTRegularConvolution,
    `CTRegularCurrent,
    `CTRegularKernel,
    `CTRegularOrder,
    `CTRegularRotate,
    `CTRegularSequence,
    `CTRegularTransition,
    `CTRegularTransitionBoundary,
    `CTRegularTransitionClient,
    `CTRegularTransitionCompare,
    `CTRegularTransitionDescent,
    `CTRegularTransitionWeight,
    `CTRegularWeak,
    `CTResolvedMass,
    `CTRichberg,
    `CTUpperTest,
    `KAWANull]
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
  logInfo m!"Audited {nLocal} declarations in {modules} CT modules and {nSource} declarations in {sources} DifferentialGeometry modules."
