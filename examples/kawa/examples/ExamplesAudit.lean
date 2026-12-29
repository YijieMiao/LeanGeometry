import BiholoCharts
import BlowupNumerics
import CurveClass
import CurveLevi
import DiscAtlas
import DiscSchwarz
import FSIntegralRadial
import FSIntegralGram
import FSIntegralChart
import LogDescent
import ProjectiveAtlas
import ProductSwap
import RuledLevi
import RuledCov
import RuledPunctured
import TorusAtlas
import BiholoPullback
import BlowupNumericsClient
import ClassLifespan
import CurveLeviClient
import FlatDescent
import SurfaceChartVolume
import FSIntegral
import ProductAtlas
import ProjectiveTopology
import SphereDensity
import ProductSwapClient
import RuledLeviClient
import RuledLeviPositive
import RuledRadial
import RuledContraction
import RuledPuncturedClient
import TorusAtlasClient
import TorusLift
import BiholoRicci
import CurveExpand
import CurveShrink
import EuclideanTransfer
import FlatDescentClient
import TorusFlow
import SurfaceChartVolumeClient
import FSIntegralClient
import ProductAtlasClient
import ProductClass
import ProductCrossHol
import ProjectiveAtlasClient
import RuledProjective
import SpaceForm
import RuledLeviPositiveClient
import RuledRadialClient
import RuledHomotopy
import TorusExamples
import CurveDegree
import VolumeTransfer
import TorusFlowClient
import ProductCrossInversion
import PlaneAtlas
import RuledIncidence
import DiscDescent
import FubiniStudy
import TorusExamplesClient
import BiholoIntegral
import TorusTransfer
import ProductCross
import PlaneAutomorphism
import PlaneMetric
import RuledCoordinates
import DiscDescentClient
import DiscMetric
import BiholoClient
import ProductForms
import SphereFlow
import ProductCrossClient
import PlaneNormRatio
import PlaneVolume
import RuledAtlas
import DiscFlow
import DiscMetricClient
import ProductCone
import ProductRicci
import ProductTrace
import SphereFlowClient
import SphereTransport
import PlaneInvariance
import PlaneVolumeClient
import RuledBlowdown
import RuledIndex
import RuledJac
import RuledOverlapMaps
import RuledVertical
import DiscFlowClient
import DiscTransfer
import ProductConeClient
import ProductFormsClient
import ProductVolume
import ProductRatio
import SphereTransportClient
import RuledCone
import RuledSections
import RuledWeights
import RuledOverlapForms
import RuledVerticalClient
import TransferModelsClient
import ProductVolumeClient
import ProductHarmonic
import RuledAtlasClient
import RuledPullback
import RuledSectionImage
import RuledForms
import RuledGlueCutoff
import RuledOverlap
import ProductBasis
import RuledSectionClass
import PlanePullback
import RuledKahler
import RuledRicci
import RuledGlue
import ProductFlow
import RuledRestriction
import PlaneLocalPullback
import RuledMeasure
import RuledClass
import RuledSupport
import RuledGlueClient
import RuledOverlapClient
import ProductFlowClient
import PlaneLine
import RuledSectionPrimitive
import RuledVolume
import RuledSupportClient
import PlaneAdapted
import PlaneClient
import PlaneForms
import RuledBundle
import RuledRestrictionClient
import RuledIntersection
import RuledVolumeClient
import SignedChart
import PlaneAdaptedBlowdown
import PlaneFormClass
import RuledBasis
import PlaneAdaptedForms
import PlaneFormsClient
import RuledCriterion
import PlaneAdaptedClient
import RuledFlow
import RuledCorrection
import PlaneDuality
import RuledFlowClient
import PlaneAdaptedDuality
import PlaneDualityClient
import KAWAExamples
import PlaneAdaptedDualityClient
import Mathlib.Util.AssertNoSorry

/-! # Audit the local examples, including private proofs, generated dependencies and clients. -/

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let wanted : List Name := [`BiholoCharts,
    `BiholoClient,
    `BiholoIntegral,
    `BiholoPullback,
    `BiholoRicci,
    `BlowupNumerics,
    `BlowupNumericsClient,
    `ClassLifespan,
    `CurveClass,
    `CurveDegree,
    `CurveExpand,
    `CurveLevi,
    `CurveLeviClient,
    `CurveShrink,
    `DiscAtlas,
    `DiscDescent,
    `DiscDescentClient,
    `DiscFlow,
    `DiscFlowClient,
    `DiscMetric,
    `DiscMetricClient,
    `DiscSchwarz,
    `DiscTransfer,
    `EuclideanTransfer,
    `FSIntegral,
    `FSIntegralChart,
    `FSIntegralClient,
    `FSIntegralGram,
    `FSIntegralRadial,
    `FlatDescent,
    `FlatDescentClient,
    `FubiniStudy,
    `KAWAExamples,
    `LogDescent,
    `PlaneAdapted,
    `PlaneAdaptedBlowdown,
    `PlaneAdaptedClient,
    `PlaneAdaptedDuality,
    `PlaneAdaptedDualityClient,
    `PlaneAdaptedForms,
    `PlaneAtlas,
    `PlaneAutomorphism,
    `PlaneClient,
    `PlaneDuality,
    `PlaneDualityClient,
    `PlaneFormClass,
    `PlaneForms,
    `PlaneFormsClient,
    `PlaneInvariance,
    `PlaneLine,
    `PlaneLocalPullback,
    `PlaneMetric,
    `PlaneNormRatio,
    `PlanePullback,
    `PlaneVolume,
    `PlaneVolumeClient,
    `ProductAtlas,
    `ProductAtlasClient,
    `ProductBasis,
    `ProductClass,
    `ProductCone,
    `ProductConeClient,
    `ProductCross,
    `ProductCrossClient,
    `ProductCrossHol,
    `ProductCrossInversion,
    `ProductFlow,
    `ProductFlowClient,
    `ProductForms,
    `ProductFormsClient,
    `ProductHarmonic,
    `ProductRatio,
    `ProductRicci,
    `ProductSwap,
    `ProductSwapClient,
    `ProductTrace,
    `ProductVolume,
    `ProductVolumeClient,
    `ProjectiveAtlas,
    `ProjectiveAtlasClient,
    `ProjectiveTopology,
    `RuledAtlas,
    `RuledAtlasClient,
    `RuledBasis,
    `RuledBlowdown,
    `RuledBundle,
    `RuledClass,
    `RuledCone,
    `RuledContraction,
    `RuledCoordinates,
    `RuledCorrection,
    `RuledCov,
    `RuledCriterion,
    `RuledFlow,
    `RuledFlowClient,
    `RuledForms,
    `RuledGlue,
    `RuledGlueClient,
    `RuledGlueCutoff,
    `RuledHomotopy,
    `RuledIncidence,
    `RuledIndex,
    `RuledIntersection,
    `RuledJac,
    `RuledKahler,
    `RuledLevi,
    `RuledLeviClient,
    `RuledLeviPositive,
    `RuledLeviPositiveClient,
    `RuledMeasure,
    `RuledOverlap,
    `RuledOverlapClient,
    `RuledOverlapForms,
    `RuledOverlapMaps,
    `RuledProjective,
    `RuledPullback,
    `RuledPunctured,
    `RuledPuncturedClient,
    `RuledRadial,
    `RuledRadialClient,
    `RuledRestriction,
    `RuledRestrictionClient,
    `RuledRicci,
    `RuledSectionClass,
    `RuledSectionImage,
    `RuledSectionPrimitive,
    `RuledSections,
    `RuledSupport,
    `RuledSupportClient,
    `RuledVertical,
    `RuledVerticalClient,
    `RuledVolume,
    `RuledVolumeClient,
    `RuledWeights,
    `SignedChart,
    `SpaceForm,
    `SphereDensity,
    `SphereFlow,
    `SphereFlowClient,
    `SphereTransport,
    `SphereTransportClient,
    `SurfaceChartVolume,
    `SurfaceChartVolumeClient,
    `TorusAtlas,
    `TorusAtlasClient,
    `TorusExamples,
    `TorusExamplesClient,
    `TorusFlow,
    `TorusFlowClient,
    `TorusLift,
    `TorusTransfer,
    `TransferModelsClient,
    `VolumeTransfer]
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
  unless modules == wanted.length && nLocal > 0 && nSource > 0 do
    throwError "Missing audit inputs"
  logInfo m!"Audited {nLocal} declarations in {modules} example modules and {nSource} declarations in {sources} DifferentialGeometry modules."
