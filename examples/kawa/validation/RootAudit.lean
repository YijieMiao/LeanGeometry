module
import Lean
import Mathlib.Util.AssertNoSorry
import all LeanGeometry.Analysis.PDE.FlatJetHessian
import all LeanGeometry.Analysis.PDE.HolderDescent
import all LeanGeometry.Analysis.PDE.HolderDet
import all LeanGeometry.Analysis.PDE.HolderGraph
import all LeanGeometry.Analysis.PDE.HolderLimit
import all LeanGeometry.Analysis.PDE.HolderLog
import all LeanGeometry.Analysis.PDE.HolderTrace
import all LeanGeometry.Analysis.PDE.InitialTimeExtension
import all LeanGeometry.Analysis.PDE.MovingRestriction
import all LeanGeometry.Analysis.PDE.ParabolicExtension
import all LeanGeometry.Analysis.PDE.ParabolicMollifier
import all LeanGeometry.Analysis.PDE.SmoothPasting
import all LeanGeometry.Analysis.PDE.TimeBootstrap
import all LeanGeometry.Analysis.PDE.TimeGluing
import all LeanGeometry.Analysis.PDE.TimeJetExtension
import all LeanGeometry.Analysis.PDE.TranslationJets
import all LeanGeometry.Analysis.PDE.UniformSpatialJets
import all LeanGeometry.Geometry.Complex.FrameHessian
import all LeanGeometry.Geometry.Kahler.ChernBianchi
import all LeanGeometry.Geometry.Kahler.ChernDerivative
import all LeanGeometry.Geometry.Kahler.ContractedBianchi
import all LeanGeometry.KahlerRicciFlow.AtlasMollifier
import all LeanGeometry.KahlerRicciFlow.AtlasPartition
import all LeanGeometry.KahlerRicciFlow.AtlasRegularity
import all LeanGeometry.KahlerRicciFlow.CalabiBackground
import all LeanGeometry.KahlerRicciFlow.CalabiBackgroundBound
import all LeanGeometry.KahlerRicciFlow.CalabiCancellation
import all LeanGeometry.KahlerRicciFlow.CalabiConnection
import all LeanGeometry.KahlerRicciFlow.CalabiCurvature
import all LeanGeometry.KahlerRicciFlow.CalabiCutoff
import all LeanGeometry.KahlerRicciFlow.CalabiDerivative
import all LeanGeometry.KahlerRicciFlow.CalabiFactor
import all LeanGeometry.KahlerRicciFlow.CalabiFirst
import all LeanGeometry.KahlerRicciFlow.CalabiIntrinsic
import all LeanGeometry.KahlerRicciFlow.CalabiKato
import all LeanGeometry.KahlerRicciFlow.CalabiLaplacian
import all LeanGeometry.KahlerRicciFlow.CalabiLocal
import all LeanGeometry.KahlerRicciFlow.CalabiMetric
import all LeanGeometry.KahlerRicciFlow.CalabiMixed
import all LeanGeometry.KahlerRicciFlow.CalabiPair
import all LeanGeometry.KahlerRicciFlow.CalabiSpace
import all LeanGeometry.KahlerRicciFlow.CalabiTensor
import all LeanGeometry.KahlerRicciFlow.CalabiTime
import all LeanGeometry.KahlerRicciFlow.CalabiUniform
import all LeanGeometry.KahlerRicciFlow.CalabiVariation
import all LeanGeometry.KahlerRicciFlow.ChartForcing
import all LeanGeometry.KahlerRicciFlow.ChartInverseBound
import all LeanGeometry.KahlerRicciFlow.ChartPatch
import all LeanGeometry.KahlerRicciFlow.ChernFrame
import all LeanGeometry.KahlerRicciFlow.CurvatureContractionBound
import all LeanGeometry.KahlerRicciFlow.DomainRealization
import all LeanGeometry.KahlerRicciFlow.ForcingApproximation
import all LeanGeometry.KahlerRicciFlow.ForcingTime
import all LeanGeometry.KahlerRicciFlow.HeatApproximation
import all LeanGeometry.KahlerRicciFlow.HeatBounds
import all LeanGeometry.KahlerRicciFlow.HeatChart
import all LeanGeometry.KahlerRicciFlow.HeatConstruction
import all LeanGeometry.KahlerRicciFlow.HeatDomain
import all LeanGeometry.KahlerRicciFlow.HeatExtension
import all LeanGeometry.KahlerRicciFlow.HeatFreezing
import all LeanGeometry.KahlerRicciFlow.HeatLift
import all LeanGeometry.KahlerRicciFlow.HeatMaximum
import all LeanGeometry.KahlerRicciFlow.HeatOperators
import all LeanGeometry.KahlerRicciFlow.HeatPerturbation
import all LeanGeometry.KahlerRicciFlow.HeatRecovery
import all LeanGeometry.KahlerRicciFlow.HeatRegularity
import all LeanGeometry.KahlerRicciFlow.HeatRestriction
import all LeanGeometry.KahlerRicciFlow.HeatSlices
import all LeanGeometry.KahlerRicciFlow.HeatTranslations
import all LeanGeometry.KahlerRicciFlow.KatoDirection
import all LeanGeometry.KahlerRicciFlow.KatoFrame
import all LeanGeometry.KahlerRicciFlow.KatoGradient
import all LeanGeometry.KahlerRicciFlow.LinearHeatBound
import all LeanGeometry.KahlerRicciFlow.MetricLinearization
import all LeanGeometry.KahlerRicciFlow.MetricPerturbation
import all LeanGeometry.KahlerRicciFlow.ParabolicLinearization
import all LeanGeometry.KahlerRicciFlow.PerturbedPotential
import all LeanGeometry.KahlerRicciFlow.PotentialDomain
import all LeanGeometry.KahlerRicciFlow.PotentialExponent
import all LeanGeometry.KahlerRicciFlow.TimeGraph
import all LeanGeometry.KahlerRicciFlow.TrialHeat
import all LeanGeometryTests.AtlasMollifier
import all LeanGeometryTests.AtlasPartition
import all LeanGeometryTests.AtlasRegularity
import all LeanGeometryTests.CalabiBackground
import all LeanGeometryTests.CalabiBackgroundBound
import all LeanGeometryTests.CalabiCancellation
import all LeanGeometryTests.CalabiConnection
import all LeanGeometryTests.CalabiCurvature
import all LeanGeometryTests.CalabiCutoff
import all LeanGeometryTests.CalabiDerivative
import all LeanGeometryTests.CalabiFactor
import all LeanGeometryTests.CalabiFirst
import all LeanGeometryTests.CalabiIntrinsic
import all LeanGeometryTests.CalabiKato
import all LeanGeometryTests.CalabiLaplacian
import all LeanGeometryTests.CalabiLocal
import all LeanGeometryTests.CalabiMetric
import all LeanGeometryTests.CalabiMixed
import all LeanGeometryTests.CalabiPair
import all LeanGeometryTests.CalabiSpace
import all LeanGeometryTests.CalabiTensor
import all LeanGeometryTests.CalabiTime
import all LeanGeometryTests.CalabiUniform
import all LeanGeometryTests.CalabiVariation
import all LeanGeometryTests.ChartInverseBound
import all LeanGeometryTests.ChartPatch
import all LeanGeometryTests.ChernBianchi
import all LeanGeometryTests.ChernDerivative
import all LeanGeometryTests.ChernFrame
import all LeanGeometryTests.ContractedBianchi
import all LeanGeometryTests.CurvatureContractionBound
import all LeanGeometryTests.DomainRealization
import all LeanGeometryTests.FlatJetHessian
import all LeanGeometryTests.ForcingApproximation
import all LeanGeometryTests.FrameHessian
import all LeanGeometryTests.HeatApproximation
import all LeanGeometryTests.HeatBounds
import all LeanGeometryTests.HeatConstruction
import all LeanGeometryTests.HeatDomain
import all LeanGeometryTests.HeatExtension
import all LeanGeometryTests.HeatFreezing
import all LeanGeometryTests.HeatLift
import all LeanGeometryTests.HeatMaximum
import all LeanGeometryTests.HeatOperators
import all LeanGeometryTests.HeatPerturbation
import all LeanGeometryTests.HeatRecovery
import all LeanGeometryTests.HeatRegularity
import all LeanGeometryTests.HeatRestriction
import all LeanGeometryTests.HeatSlices
import all LeanGeometryTests.HeatTranslations
import all LeanGeometryTests.HolderLimit
import all LeanGeometryTests.HolderTrace
import all LeanGeometryTests.InitialTimeExtension
import all LeanGeometryTests.KatoDirection
import all LeanGeometryTests.KatoFrame
import all LeanGeometryTests.KatoGradient
import all LeanGeometryTests.MetricPerturbation
import all LeanGeometryTests.MovingRestriction
import all LeanGeometryTests.ParabolicExtension
import all LeanGeometryTests.ParabolicLinearization
import all LeanGeometryTests.ParabolicMollifier
import all LeanGeometryTests.PotentialDomain
import all LeanGeometryTests.PotentialExponent
import all LeanGeometryTests.ShortTime
import all LeanGeometryTests.SmoothPasting
import all LeanGeometryTests.TimeBootstrap
import all LeanGeometryTests.TimeGluing
import all LeanGeometryTests.TimeGraph
import all LeanGeometryTests.TimeJetExtension
import all LeanGeometryTests.TranslationJets
import all LeanGeometryTests.TrialHeat
import all LeanGeometryTests.UniformSpatialJets

open Lean Elab Command

run_cmd do
  let wanted : List String := ["LeanGeometry.Analysis.PDE.FlatJetHessian", "LeanGeometry.Analysis.PDE.HolderDescent", "LeanGeometry.Analysis.PDE.HolderDet", "LeanGeometry.Analysis.PDE.HolderGraph", "LeanGeometry.Analysis.PDE.HolderLimit", "LeanGeometry.Analysis.PDE.HolderLog", "LeanGeometry.Analysis.PDE.HolderTrace", "LeanGeometry.Analysis.PDE.InitialTimeExtension", "LeanGeometry.Analysis.PDE.MovingRestriction", "LeanGeometry.Analysis.PDE.ParabolicExtension", "LeanGeometry.Analysis.PDE.ParabolicMollifier", "LeanGeometry.Analysis.PDE.SmoothPasting", "LeanGeometry.Analysis.PDE.TimeBootstrap", "LeanGeometry.Analysis.PDE.TimeGluing", "LeanGeometry.Analysis.PDE.TimeJetExtension", "LeanGeometry.Analysis.PDE.TranslationJets", "LeanGeometry.Analysis.PDE.UniformSpatialJets", "LeanGeometry.Geometry.Complex.FrameHessian", "LeanGeometry.Geometry.Kahler.ChernBianchi", "LeanGeometry.Geometry.Kahler.ChernDerivative", "LeanGeometry.Geometry.Kahler.ContractedBianchi", "LeanGeometry.KahlerRicciFlow.AtlasMollifier", "LeanGeometry.KahlerRicciFlow.AtlasPartition", "LeanGeometry.KahlerRicciFlow.AtlasRegularity", "LeanGeometry.KahlerRicciFlow.CalabiBackground", "LeanGeometry.KahlerRicciFlow.CalabiBackgroundBound", "LeanGeometry.KahlerRicciFlow.CalabiCancellation", "LeanGeometry.KahlerRicciFlow.CalabiConnection", "LeanGeometry.KahlerRicciFlow.CalabiCurvature", "LeanGeometry.KahlerRicciFlow.CalabiCutoff", "LeanGeometry.KahlerRicciFlow.CalabiDerivative", "LeanGeometry.KahlerRicciFlow.CalabiFactor", "LeanGeometry.KahlerRicciFlow.CalabiFirst", "LeanGeometry.KahlerRicciFlow.CalabiIntrinsic", "LeanGeometry.KahlerRicciFlow.CalabiKato", "LeanGeometry.KahlerRicciFlow.CalabiLaplacian", "LeanGeometry.KahlerRicciFlow.CalabiLocal", "LeanGeometry.KahlerRicciFlow.CalabiMetric", "LeanGeometry.KahlerRicciFlow.CalabiMixed", "LeanGeometry.KahlerRicciFlow.CalabiPair", "LeanGeometry.KahlerRicciFlow.CalabiSpace", "LeanGeometry.KahlerRicciFlow.CalabiTensor", "LeanGeometry.KahlerRicciFlow.CalabiTime", "LeanGeometry.KahlerRicciFlow.CalabiUniform", "LeanGeometry.KahlerRicciFlow.CalabiVariation", "LeanGeometry.KahlerRicciFlow.ChartForcing", "LeanGeometry.KahlerRicciFlow.ChartInverseBound", "LeanGeometry.KahlerRicciFlow.ChartPatch", "LeanGeometry.KahlerRicciFlow.ChernFrame", "LeanGeometry.KahlerRicciFlow.CurvatureContractionBound", "LeanGeometry.KahlerRicciFlow.DomainRealization", "LeanGeometry.KahlerRicciFlow.ForcingApproximation", "LeanGeometry.KahlerRicciFlow.ForcingTime", "LeanGeometry.KahlerRicciFlow.HeatApproximation", "LeanGeometry.KahlerRicciFlow.HeatBounds", "LeanGeometry.KahlerRicciFlow.HeatChart", "LeanGeometry.KahlerRicciFlow.HeatConstruction", "LeanGeometry.KahlerRicciFlow.HeatDomain", "LeanGeometry.KahlerRicciFlow.HeatExtension", "LeanGeometry.KahlerRicciFlow.HeatFreezing", "LeanGeometry.KahlerRicciFlow.HeatLift", "LeanGeometry.KahlerRicciFlow.HeatMaximum", "LeanGeometry.KahlerRicciFlow.HeatOperators", "LeanGeometry.KahlerRicciFlow.HeatPerturbation", "LeanGeometry.KahlerRicciFlow.HeatRecovery", "LeanGeometry.KahlerRicciFlow.HeatRegularity", "LeanGeometry.KahlerRicciFlow.HeatRestriction", "LeanGeometry.KahlerRicciFlow.HeatSlices", "LeanGeometry.KahlerRicciFlow.HeatTranslations", "LeanGeometry.KahlerRicciFlow.KatoDirection", "LeanGeometry.KahlerRicciFlow.KatoFrame", "LeanGeometry.KahlerRicciFlow.KatoGradient", "LeanGeometry.KahlerRicciFlow.LinearHeatBound", "LeanGeometry.KahlerRicciFlow.MetricLinearization", "LeanGeometry.KahlerRicciFlow.MetricPerturbation", "LeanGeometry.KahlerRicciFlow.ParabolicLinearization", "LeanGeometry.KahlerRicciFlow.PerturbedPotential", "LeanGeometry.KahlerRicciFlow.PotentialDomain", "LeanGeometry.KahlerRicciFlow.PotentialExponent", "LeanGeometry.KahlerRicciFlow.TimeGraph", "LeanGeometry.KahlerRicciFlow.TrialHeat", "LeanGeometryTests.AtlasMollifier", "LeanGeometryTests.AtlasPartition", "LeanGeometryTests.AtlasRegularity", "LeanGeometryTests.CalabiBackground", "LeanGeometryTests.CalabiBackgroundBound", "LeanGeometryTests.CalabiCancellation", "LeanGeometryTests.CalabiConnection", "LeanGeometryTests.CalabiCurvature", "LeanGeometryTests.CalabiCutoff", "LeanGeometryTests.CalabiDerivative", "LeanGeometryTests.CalabiFactor", "LeanGeometryTests.CalabiFirst", "LeanGeometryTests.CalabiIntrinsic", "LeanGeometryTests.CalabiKato", "LeanGeometryTests.CalabiLaplacian", "LeanGeometryTests.CalabiLocal", "LeanGeometryTests.CalabiMetric", "LeanGeometryTests.CalabiMixed", "LeanGeometryTests.CalabiPair", "LeanGeometryTests.CalabiSpace", "LeanGeometryTests.CalabiTensor", "LeanGeometryTests.CalabiTime", "LeanGeometryTests.CalabiUniform", "LeanGeometryTests.CalabiVariation", "LeanGeometryTests.ChartInverseBound", "LeanGeometryTests.ChartPatch", "LeanGeometryTests.ChernBianchi", "LeanGeometryTests.ChernDerivative", "LeanGeometryTests.ChernFrame", "LeanGeometryTests.ContractedBianchi", "LeanGeometryTests.CurvatureContractionBound", "LeanGeometryTests.DomainRealization", "LeanGeometryTests.FlatJetHessian", "LeanGeometryTests.ForcingApproximation", "LeanGeometryTests.FrameHessian", "LeanGeometryTests.HeatApproximation", "LeanGeometryTests.HeatBounds", "LeanGeometryTests.HeatConstruction", "LeanGeometryTests.HeatDomain", "LeanGeometryTests.HeatExtension", "LeanGeometryTests.HeatFreezing", "LeanGeometryTests.HeatLift", "LeanGeometryTests.HeatMaximum", "LeanGeometryTests.HeatOperators", "LeanGeometryTests.HeatPerturbation", "LeanGeometryTests.HeatRecovery", "LeanGeometryTests.HeatRegularity", "LeanGeometryTests.HeatRestriction", "LeanGeometryTests.HeatSlices", "LeanGeometryTests.HeatTranslations", "LeanGeometryTests.HolderLimit", "LeanGeometryTests.HolderTrace", "LeanGeometryTests.InitialTimeExtension", "LeanGeometryTests.KatoDirection", "LeanGeometryTests.KatoFrame", "LeanGeometryTests.KatoGradient", "LeanGeometryTests.MetricPerturbation", "LeanGeometryTests.MovingRestriction", "LeanGeometryTests.ParabolicExtension", "LeanGeometryTests.ParabolicLinearization", "LeanGeometryTests.ParabolicMollifier", "LeanGeometryTests.PotentialDomain", "LeanGeometryTests.PotentialExponent", "LeanGeometryTests.ShortTime", "LeanGeometryTests.SmoothPasting", "LeanGeometryTests.TimeBootstrap", "LeanGeometryTests.TimeGluing", "LeanGeometryTests.TimeGraph", "LeanGeometryTests.TimeJetExtension", "LeanGeometryTests.TranslationJets", "LeanGeometryTests.TrialHeat", "LeanGeometryTests.UniformSpatialJets"]
  let env ← getEnv
  let mut count := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless wanted.contains mod.module.toString do continue
    count := count + 1
    for ci in data.constants do
      let axs ← collectAxioms ci.name
      for ax in axs do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "Disallowed axiom {ax} for {ci.name}"
      let id := mkIdent ci.name
      elabCommand (← `(assert_no_sorry $id:ident))
      elabCommand (← `(#print axioms $id:ident))
  unless count == wanted.length do
    throwError "Missing modules: found {count} of {wanted.length}"
  logInfo m!"Root audit passed for {count} local modules."
