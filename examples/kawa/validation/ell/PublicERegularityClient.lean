module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

section
noncomputable section
namespace KAWA.Elliptic
open KAWA.Yau
open KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 4500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

open LeanGeometry IsManifold
open scoped Matrix.Norms.Elementwise

example [NeZero n] (q : ↥(closedForms n X)) (hq : IsKahler q)
    (F : FunR) (u : X → ℝ)
    (hs : ∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z)
    (hh : LocallyHolderHessian n (1/2) u)
    (he : ∀ j : Chart n X, ∀ z ∈ j.val.target,
      (metricMatrix q j z + chartLevi u j z).PosDef ∧
      Real.log ((metricMatrix q j z + chartLevi u j z).det.re /
        (metricMatrix q j z).det.re) = F (j.val.symm z)) :
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ u :=
  kahler_regular q hq F u hs hh he


assert_no_sorry log_equation_regular
#print axioms log_equation_regular
assert_no_sorry kahler_regular
#print axioms kahler_regular

end KAWA.Elliptic
