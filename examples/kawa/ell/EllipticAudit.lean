import EAllCharts
import EAtlas
import EAugment
import ETranslateTest
import EFormula
import ECoercive
import ECoercivity
import ECompact
import ESquareEnergy
import ECoordinateBlock
import EHigher
import EGradient
import ENullForm
import EHeat
import ERealizeData
import ETime
import ESeq
import EJetConstraint
import ELogSymbol
import ELift
import ELog
import ESpatial
import ERicciJet
import ERicciBound
import EProject
import EAllChartsClient
import EGraphLimit
import EAtlasClient
import EAugmentClient
import ETranslateTestClient
import ECoerciveClient
import EMax
import ECoercivityClient
import ECompactClient
import EContinueStep
import ESquareEnergyClient
import ECoordinateBlockClient
import EDifferentiate
import EGradientBlock
import ENullFormClient
import EHeatClient
import ERealizeDataClient
import EIteration
import ESeqClient
import ELeviSymbol
import ELogSymbolClient
import ELiftClient
import ETrace
import ELogClient
import ESpatialClient
import ERicciJetClient
import ELower
import EResidual
import EGraphLimitClient
import EMaxClient
import EContinueStepClient
import EAutonomous
import ELeviSymbolClient
import EInverse
import ETraceClient
import ECalabi
import ERegular
import EResidualClient
import EAutonomousClient
import EConstraint
import EForce
import ECalabiClient
import ETraceCompact
import EFixed
import EBlock
import EConstraintClient
import EGradientBlockClient
import ECauchy
import ETraceLift
import ETraceCompactClient
import ESolve
import ETraceSystem
import EGraphCompact
import EOpen
import EFrame
import EJetConstraintClient
import ELimit
import EContinue
import EHolder
import EOpenClient
import ERealEquation
import EClosed
import ELimitClient
import EContinueClient
import ERealize
import EHessianChart
import EHolderLimit
import EHolderOpen
import ERealLocal
import EClosedClient
import ERealizeSmooth
import ERealizeClient
import EHessianChartClient
import EHolderLimitClient
import EHolderOpenClient
import EHolderPath
import ELogEquation
import ERealEquationClient
import ERealizeSmoothClient
import EStrict
import EHolderPathClient
import EHolderVolume
import ERegularity
import EStrictClient
import EHolderVolumeClient
import EStrictRatio
import ERegularityClient
import ESmoothPath
import EStrictRatioClient
import EYau
import ESmoothPathClient
import EYauClient
import KAWAElliptic
import Mathlib.Util.AssertNoSorry

/-! # Audit the current results, including private proofs, generated dependencies and clients. -/

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let wanted : List Name := [`EAllCharts,
    `EAllChartsClient,
    `EAtlas,
    `EAtlasClient,
    `EAugment,
    `EAugmentClient,
    `EAutonomous,
    `EAutonomousClient,
    `EBlock,
    `ECalabi,
    `ECalabiClient,
    `ECauchy,
    `EClosed,
    `EClosedClient,
    `ECoercive,
    `ECoerciveClient,
    `ECoercivity,
    `ECoercivityClient,
    `ECompact,
    `ECompactClient,
    `EConstraint,
    `EConstraintClient,
    `EContinue,
    `EContinueClient,
    `EContinueStep,
    `EContinueStepClient,
    `ECoordinateBlock,
    `ECoordinateBlockClient,
    `EDifferentiate,
    `EFixed,
    `EForce,
    `EFormula,
    `EFrame,
    `EGradient,
    `EGradientBlock,
    `EGradientBlockClient,
    `EGraphCompact,
    `EGraphLimit,
    `EGraphLimitClient,
    `EHeat,
    `EHeatClient,
    `EHessianChart,
    `EHessianChartClient,
    `EHigher,
    `EHolder,
    `EHolderLimit,
    `EHolderLimitClient,
    `EHolderOpen,
    `EHolderOpenClient,
    `EHolderPath,
    `EHolderPathClient,
    `EHolderVolume,
    `EHolderVolumeClient,
    `EInverse,
    `EIteration,
    `EJetConstraint,
    `EJetConstraintClient,
    `ELeviSymbol,
    `ELeviSymbolClient,
    `ELift,
    `ELiftClient,
    `ELimit,
    `ELimitClient,
    `ELog,
    `ELogClient,
    `ELogEquation,
    `ELogSymbol,
    `ELogSymbolClient,
    `ELower,
    `EMax,
    `EMaxClient,
    `ENullForm,
    `ENullFormClient,
    `EOpen,
    `EOpenClient,
    `EProject,
    `ERealEquation,
    `ERealEquationClient,
    `ERealLocal,
    `ERealize,
    `ERealizeClient,
    `ERealizeData,
    `ERealizeDataClient,
    `ERealizeSmooth,
    `ERealizeSmoothClient,
    `ERegular,
    `ERegularity,
    `ERegularityClient,
    `EResidual,
    `EResidualClient,
    `ERicciBound,
    `ERicciJet,
    `ERicciJetClient,
    `ESeq,
    `ESeqClient,
    `ESmoothPath,
    `ESmoothPathClient,
    `ESolve,
    `ESpatial,
    `ESpatialClient,
    `ESquareEnergy,
    `ESquareEnergyClient,
    `EStrict,
    `EStrictClient,
    `EStrictRatio,
    `EStrictRatioClient,
    `ETime,
    `ETrace,
    `ETraceClient,
    `ETraceCompact,
    `ETraceCompactClient,
    `ETraceLift,
    `ETraceSystem,
    `ETranslateTest,
    `ETranslateTestClient,
    `EYau,
    `EYauClient,
    `KAWAElliptic]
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
  logInfo m!"Audited {nLocal} declarations in {modules} current modules and {nSource} declarations in {sources} DifferentialGeometry modules."
