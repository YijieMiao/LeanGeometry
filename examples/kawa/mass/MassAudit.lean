import MByParts
import MTest
import MCoercive
import MMeasure
import MSharp
import MPositive
import MSlope
import MDual
import MByPartsClient
import MProbe
import MCoerciveClient
import MAction
import MMeasureClient
import MSharpClient
import MPositiveClient
import MSlopeClient
import MSlopeNefClient
import MDualClient
import MOrder
import MProbeClient
import MProbePair
import MActionClient
import MAdjoint
import MComparison
import MCurrent
import MProbePairClient
import MWeight
import MAdjointClient
import MTracePotential
import MStrict
import MCurrentClient
import MChart
import MTransport
import MGerm
import MScalarRigidity
import MTracePotentialClient
import MRatio
import MCycle
import MTransportClient
import MGermClient
import MScalarRigidityClient
import MRatioClient
import MRatioMixed
import MClosed
import MDetect
import MTwice
import MRatioMixedClient
import MOverlap
import MRegular
import MRepresent
import MDetectClient
import MPotential
import MRegularClient
import MRatioCurrentClient
import MDensity
import MRealize
import MLift
import MContact
import MSmooth
import KAWAMass
import Mathlib.Util.AssertNoSorry

/-! # Audit the current results, including private proofs, generated dependencies and clients. -/

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let wanted : List Name := [`KAWAMass,
    `MAction,
    `MActionClient,
    `MAdjoint,
    `MAdjointClient,
    `MByParts,
    `MByPartsClient,
    `MChart,
    `MClosed,
    `MCoercive,
    `MCoerciveClient,
    `MComparison,
    `MContact,
    `MCurrent,
    `MCurrentClient,
    `MCycle,
    `MDensity,
    `MDetect,
    `MDetectClient,
    `MDual,
    `MDualClient,
    `MGerm,
    `MGermClient,
    `MLift,
    `MMeasure,
    `MMeasureClient,
    `MOrder,
    `MOverlap,
    `MPositive,
    `MPositiveClient,
    `MPotential,
    `MProbe,
    `MProbeClient,
    `MProbePair,
    `MProbePairClient,
    `MRatio,
    `MRatioClient,
    `MRatioCurrentClient,
    `MRatioMixed,
    `MRatioMixedClient,
    `MRealize,
    `MRegular,
    `MRegularClient,
    `MRepresent,
    `MScalarRigidity,
    `MScalarRigidityClient,
    `MSharp,
    `MSharpClient,
    `MSlope,
    `MSlopeClient,
    `MSlopeNefClient,
    `MSmooth,
    `MStrict,
    `MTest,
    `MTracePotential,
    `MTracePotentialClient,
    `MTransport,
    `MTransportClient,
    `MTwice,
    `MWeight]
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
