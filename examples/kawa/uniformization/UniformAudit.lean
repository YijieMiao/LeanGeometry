import RMT4.cindex
import RMT4.uniform
import RiemannDynamics.Analysis.Potential.PoissonDirichlet
import RiemannDynamics.Analysis.Winding.Basic
import RiemannDynamics.NormalFamilies.Basic
import RiemannDynamics.Sphere.Basic
import UniAbelianDisk
import UniAbelianTorus
import UniDiscTransfer
import UniModel
import UniPlaneAffine
import RMT4.has_sqrt
import RMT4.to_mathlib
import RMT4.hurwitz
import RiemannDynamics.Analysis.Potential.HarmonicHarnack
import RiemannDynamics.Analysis.Potential.Subharmonic
import RiemannDynamics.Surface.GenusSurface.Basic
import RiemannDynamics.Sphere.MobiusAction
import RiemannDynamics.Sphere.SphericalMetric
import UniAbelianCover
import UniAbelianDiskClient
import UniAbelianTorusClient
import UniModelClient
import RiemannDynamics.Analysis.Winding.GridPrimitives.Basic
import RMT4.deriv_inj
import RiemannDynamics.Analysis.Potential.PerronEnvelope
import RiemannDynamics.Surface.WindingFunctionals
import RiemannDynamics.NormalFamilies.Spherical
import UniAbelianCoverClient
import UniDiscLift
import RiemannDynamics.Analysis.Winding.GridPrimitives.Join
import RMT4.defs
import RiemannDynamics.Analysis.GrotzschRing.RingPotential
import UniWinding
import RiemannDynamics.Uniformization.SphereManifold
import UniDiscLiftClient
import RiemannDynamics.Analysis.Winding.GridPrimitives.Loop
import RMT4.Spaces
import RMT4.etape2
import RiemannDynamics.Uniformization.Perron.HarmonicTransfer
import UniWindingClient
import RiemannDynamics.Uniformization.HolomorphicEquiv
import RiemannDynamics.Uniformization.Perron.PathCover
import UniSphere
import RiemannDynamics.Analysis.Winding.GridPrimitives.Primitives
import RMT4.Montel
import RiemannDynamics.Uniformization.Perron.SurfaceHarmonic
import RiemannDynamics.Uniformization.CoverCountable
import UniAbelianPath
import UniPlaneDeck
import UniSphereTopology
import UniCompact
import UniSphereClient
import RMT4.Main
import RiemannDynamics.Uniformization.Perron.GreensFunction.Basic
import UniAbelianPathClient
import UniPlaneCover
import UniPlanePeriods
import UniProper
import UniSphereTopologyClient
import UniCompactClient
import RiemannDynamics.Uniformization.Perron.GreensFunction.Envelope
import UniPlaneDescend
import UniNoPlane
import UniDiscGroup
import RiemannDynamics.Uniformization.Perron.GreensFunction.GreenMap
import UniPlane
import UniNoPlaneClient
import UniDiskQuotient
import RiemannDynamics.Uniformization.Perron.GreensFunction.Injective
import UniPlaneClient
import UniPlaneLattice
import RiemannDynamics.Uniformization.Perron.GreenSymmetry.Transport
import UniPlaneLatticeClient
import RiemannDynamics.Uniformization.Perron.GreenSymmetry.Symmetry
import RiemannDynamics.Uniformization.Perron.Myrberg.DeckSum
import RiemannDynamics.Uniformization.Perron.Myrberg.Transfer
import RiemannDynamics.Uniformization.Perron.BipolarGreen.Pieces
import RiemannDynamics.Uniformization.Perron.BipolarGreen.Harnack
import RiemannDynamics.Uniformization.Perron.BipolarGreen.DriftBound
import RiemannDynamics.Uniformization.Perron.BipolarGreen.ExteriorBound
import RiemannDynamics.Uniformization.Perron.BipolarGreen.Barrier
import RiemannDynamics.Uniformization.Perron.BipolarGreen.Limit
import RiemannDynamics.Uniformization.Perron.BipolarGreen.DipoleMap
import RiemannDynamics.Uniformization.Perron.BipolarGreen.Injective
import RiemannDynamics.Uniformization.Perron.BipolarGreen.Assembly
import RiemannDynamics.Uniformization.Trichotomy
import UniClassify
import UniCurves
import KAWASection35
import UniCurvesClient
import Mathlib.Util.AssertNoSorry

/-! # Audit the uniformization and the topology-to-flow clients, including private proofs, generated dependencies and clients. -/

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let wanted : List Name := [`KAWASection35,
    `RMT4.Main,
    `RMT4.Montel,
    `RMT4.Spaces,
    `RMT4.cindex,
    `RMT4.defs,
    `RMT4.deriv_inj,
    `RMT4.etape2,
    `RMT4.has_sqrt,
    `RMT4.hurwitz,
    `RMT4.to_mathlib,
    `RMT4.uniform,
    `RiemannDynamics.Analysis.GrotzschRing.RingPotential,
    `RiemannDynamics.Analysis.Potential.HarmonicHarnack,
    `RiemannDynamics.Analysis.Potential.PerronEnvelope,
    `RiemannDynamics.Analysis.Potential.PoissonDirichlet,
    `RiemannDynamics.Analysis.Potential.Subharmonic,
    `RiemannDynamics.Analysis.Winding.Basic,
    `RiemannDynamics.Analysis.Winding.GridPrimitives.Basic,
    `RiemannDynamics.Analysis.Winding.GridPrimitives.Join,
    `RiemannDynamics.Analysis.Winding.GridPrimitives.Loop,
    `RiemannDynamics.Analysis.Winding.GridPrimitives.Primitives,
    `RiemannDynamics.NormalFamilies.Basic,
    `RiemannDynamics.NormalFamilies.Spherical,
    `RiemannDynamics.Sphere.Basic,
    `RiemannDynamics.Sphere.MobiusAction,
    `RiemannDynamics.Sphere.SphericalMetric,
    `RiemannDynamics.Surface.GenusSurface.Basic,
    `RiemannDynamics.Surface.WindingFunctionals,
    `RiemannDynamics.Uniformization.CoverCountable,
    `RiemannDynamics.Uniformization.HolomorphicEquiv,
    `RiemannDynamics.Uniformization.Perron.BipolarGreen.Assembly,
    `RiemannDynamics.Uniformization.Perron.BipolarGreen.Barrier,
    `RiemannDynamics.Uniformization.Perron.BipolarGreen.DipoleMap,
    `RiemannDynamics.Uniformization.Perron.BipolarGreen.DriftBound,
    `RiemannDynamics.Uniformization.Perron.BipolarGreen.ExteriorBound,
    `RiemannDynamics.Uniformization.Perron.BipolarGreen.Harnack,
    `RiemannDynamics.Uniformization.Perron.BipolarGreen.Injective,
    `RiemannDynamics.Uniformization.Perron.BipolarGreen.Limit,
    `RiemannDynamics.Uniformization.Perron.BipolarGreen.Pieces,
    `RiemannDynamics.Uniformization.Perron.GreenSymmetry.Symmetry,
    `RiemannDynamics.Uniformization.Perron.GreenSymmetry.Transport,
    `RiemannDynamics.Uniformization.Perron.GreensFunction.Basic,
    `RiemannDynamics.Uniformization.Perron.GreensFunction.Envelope,
    `RiemannDynamics.Uniformization.Perron.GreensFunction.GreenMap,
    `RiemannDynamics.Uniformization.Perron.GreensFunction.Injective,
    `RiemannDynamics.Uniformization.Perron.HarmonicTransfer,
    `RiemannDynamics.Uniformization.Perron.Myrberg.DeckSum,
    `RiemannDynamics.Uniformization.Perron.Myrberg.Transfer,
    `RiemannDynamics.Uniformization.Perron.PathCover,
    `RiemannDynamics.Uniformization.Perron.SurfaceHarmonic,
    `RiemannDynamics.Uniformization.SphereManifold,
    `RiemannDynamics.Uniformization.Trichotomy,
    `UniAbelianCover,
    `UniAbelianCoverClient,
    `UniAbelianDisk,
    `UniAbelianDiskClient,
    `UniAbelianPath,
    `UniAbelianPathClient,
    `UniAbelianTorus,
    `UniAbelianTorusClient,
    `UniClassify,
    `UniCompact,
    `UniCompactClient,
    `UniCurves,
    `UniCurvesClient,
    `UniDiscGroup,
    `UniDiscLift,
    `UniDiscLiftClient,
    `UniDiscTransfer,
    `UniDiskQuotient,
    `UniModel,
    `UniModelClient,
    `UniNoPlane,
    `UniNoPlaneClient,
    `UniPlane,
    `UniPlaneAffine,
    `UniPlaneClient,
    `UniPlaneCover,
    `UniPlaneDeck,
    `UniPlaneDescend,
    `UniPlaneLattice,
    `UniPlaneLatticeClient,
    `UniPlanePeriods,
    `UniProper,
    `UniSphere,
    `UniSphereClient,
    `UniSphereTopology,
    `UniSphereTopologyClient,
    `UniWinding,
    `UniWindingClient]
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
  logInfo m!"Audited {nLocal} declarations in {modules} uniformization modules and {nSource} declarations in {sources} DifferentialGeometry modules."
