import SectionBoundaryRay
import SectionBoundedScalar
import SectionEndpoint
import SectionCollapsePullback
import SectionSurfaceTransition
import SectionSurfaceMass
import SectionExtinction
import SectionLocalBounds
import SectionLocalCauchy
import SectionBoundedPotential
import SectionRealization
import SectionLocalPull
import SectionSurfaceTransitionClient
import SectionExceptionalMass
import SectionPoint
import SectionLocalPotential
import SectionLocalEquation
import SectionBoundedEquivalence
import SectionNoncollapse
import SectionTorus
import SectionLocalPullClient
import SectionPullEndpoint
import SectionAmbientClass
import SectionLocalCurvature
import SectionLocalEquationClient
import SectionBoundedClient
import SectionBoundedSemipositive
import SectionCollapse
import SectionCorrection
import SectionPullEndpointClient
import SectionLocalRegular
import SectionLocalSingular
import SectionBoundedExamples
import SectionCollapseExamples
import SectionCollapseFibration
import SectionBlowup
import SectionEquation
import SectionLocalExceptional
import SectionLocalRegularClient
import SectionLocalSingularClient
import SectionBoundedExamplesClient
import SectionCollapseClient
import SectionCollapsePotential
import SectionDivisor
import SectionPrintedVolume
import SectionSurfaceDensity
import SectionBeyondTime
import SectionLocalExceptionalClient
import SectionCollapseFibrationClient
import SectionLogPole
import SectionPositiveMass
import SectionPoleBarrier
import SectionPoleIntegrable
import SectionWeightedLog
import SectionBlowdownLimit
import SectionRegularLimit
import SectionWeightedObstruction
import SectionPoleIntegrableClient
import SectionExceptionalLimit
import SectionLocalAnalytic
import SectionAmbientClassClient
import SectionLocalAnalyticClient
import SectionSurfaceNull
import SectionExample
import SectionKahlerNull
import SectionNullRay
import SectionWeightedExample
import SectionRayBarrier
import SectionWeightedClient
import SectionWeightedTransfer
import SectionSurfaceFlow
import SectionBoundaryRayClient
import SectionWeightedRicci
import SectionSingularAnalytic
import SectionBigBarrier
import SectionWeightedRicciClient
import KAWASection4
import SectionBigClient
import SectionExpectedClient
import SectionRayClient
import Mathlib.Util.AssertNoSorry

/-! # Audit the finite-time results, including private proofs, generated dependencies and clients. -/

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let wanted : List Name := [`KAWASection4,
    `SectionAmbientClass,
    `SectionAmbientClassClient,
    `SectionBeyondTime,
    `SectionBigBarrier,
    `SectionBigClient,
    `SectionBlowdownLimit,
    `SectionBlowup,
    `SectionBoundaryRay,
    `SectionBoundaryRayClient,
    `SectionBoundedClient,
    `SectionBoundedEquivalence,
    `SectionBoundedExamples,
    `SectionBoundedExamplesClient,
    `SectionBoundedPotential,
    `SectionBoundedScalar,
    `SectionBoundedSemipositive,
    `SectionCollapse,
    `SectionCollapseClient,
    `SectionCollapseExamples,
    `SectionCollapseFibration,
    `SectionCollapseFibrationClient,
    `SectionCollapsePotential,
    `SectionCollapsePullback,
    `SectionCorrection,
    `SectionDivisor,
    `SectionEndpoint,
    `SectionEquation,
    `SectionExample,
    `SectionExceptionalLimit,
    `SectionExceptionalMass,
    `SectionExpectedClient,
    `SectionExtinction,
    `SectionKahlerNull,
    `SectionLocalAnalytic,
    `SectionLocalAnalyticClient,
    `SectionLocalBounds,
    `SectionLocalCauchy,
    `SectionLocalCurvature,
    `SectionLocalEquation,
    `SectionLocalEquationClient,
    `SectionLocalExceptional,
    `SectionLocalExceptionalClient,
    `SectionLocalPotential,
    `SectionLocalPull,
    `SectionLocalPullClient,
    `SectionLocalRegular,
    `SectionLocalRegularClient,
    `SectionLocalSingular,
    `SectionLocalSingularClient,
    `SectionLogPole,
    `SectionNoncollapse,
    `SectionNullRay,
    `SectionPoint,
    `SectionPoleBarrier,
    `SectionPoleIntegrable,
    `SectionPoleIntegrableClient,
    `SectionPositiveMass,
    `SectionPrintedVolume,
    `SectionPullEndpoint,
    `SectionPullEndpointClient,
    `SectionRayBarrier,
    `SectionRayClient,
    `SectionRealization,
    `SectionRegularLimit,
    `SectionSingularAnalytic,
    `SectionSurfaceDensity,
    `SectionSurfaceFlow,
    `SectionSurfaceMass,
    `SectionSurfaceNull,
    `SectionSurfaceTransition,
    `SectionSurfaceTransitionClient,
    `SectionTorus,
    `SectionWeightedClient,
    `SectionWeightedExample,
    `SectionWeightedLog,
    `SectionWeightedObstruction,
    `SectionWeightedRicci,
    `SectionWeightedRicciClient,
    `SectionWeightedTransfer]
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
  logInfo m!"Audited {nLocal} declarations in {modules} §4 modules and {nSource} declarations in {sources} DifferentialGeometry modules."
