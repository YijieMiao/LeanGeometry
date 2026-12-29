import YParam
import YUpper
import YKernel
import YHeat
import YFlat
import YClopen
import YStrict
import YCompact
import YWeakLimit
import YPositive
import YDensity
import YParamClient
import YKernelClient
import YUpperClient
import YHeatClient
import YLone
import YFlatClient
import YUnique
import YStrictClient
import YCompactClient
import YWeakLimitClient
import YPositiveClient
import YDensityClient
import YApprox
import YLoneClient
import YMean
import YCurve
import YLinear
import YTrace
import YApproxClient
import YMeanClient
import YCurveBarrier
import YCurveClient
import YBalance
import YLinearClient
import YNormalize
import YPath
import YCurveBarrierClient
import YBot
import YTest
import YUnit
import YNormalizeClient
import YEquicont
import YExp
import YLimit
import YOsc
import YScale
import YCurrent
import YSolveApprox
import YWeak
import YExpClient
import YLimitClient
import YEquivalence
import YCompare
import YGerm
import YDistribution
import YControl
import YMatrix
import YContact
import YGlobal
import YTestClient
import YCZero
import YBelow
import YRegular
import YCZeroClient
import YClosure
import YPrecompact
import YGlobalClient
import YClosureClient
import YPrecompactClient
import YStability
import YBoth
import KAWAYau
import YStabilityClient
import Mathlib.Util.AssertNoSorry

/-! # Audit the current results, including private proofs, generated dependencies and clients. -/

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let wanted : List Name := [`KAWAYau,
    `YApprox,
    `YApproxClient,
    `YBalance,
    `YBelow,
    `YBot,
    `YBoth,
    `YCZero,
    `YCZeroClient,
    `YClopen,
    `YClosure,
    `YClosureClient,
    `YCompact,
    `YCompactClient,
    `YCompare,
    `YContact,
    `YControl,
    `YCurrent,
    `YCurve,
    `YCurveBarrier,
    `YCurveBarrierClient,
    `YCurveClient,
    `YDensity,
    `YDensityClient,
    `YDistribution,
    `YEquicont,
    `YEquivalence,
    `YExp,
    `YExpClient,
    `YFlat,
    `YFlatClient,
    `YGerm,
    `YGlobal,
    `YGlobalClient,
    `YHeat,
    `YHeatClient,
    `YKernel,
    `YKernelClient,
    `YLimit,
    `YLimitClient,
    `YLinear,
    `YLinearClient,
    `YLone,
    `YLoneClient,
    `YMatrix,
    `YMean,
    `YMeanClient,
    `YNormalize,
    `YNormalizeClient,
    `YOsc,
    `YParam,
    `YParamClient,
    `YPath,
    `YPositive,
    `YPositiveClient,
    `YPrecompact,
    `YPrecompactClient,
    `YRegular,
    `YScale,
    `YSolveApprox,
    `YStability,
    `YStabilityClient,
    `YStrict,
    `YStrictClient,
    `YTest,
    `YTestClient,
    `YTrace,
    `YUnique,
    `YUnit,
    `YUpper,
    `YUpperClient,
    `YWeak,
    `YWeakLimit,
    `YWeakLimitClient]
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
