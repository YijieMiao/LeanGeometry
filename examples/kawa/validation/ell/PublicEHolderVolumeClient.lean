module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # Using the regularity-only reduction for smooth and singular data -/

section
noncomputable section
namespace KAWA.Elliptic
open KAWA.Yau
open KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

variable [NeZero n] [ConnectedSpace X]
variable (hreg : ∀ (q : ↥(closedForms n X)) (_ : IsKahler q)
    (L : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯) (v : X → ℝ),
    (∀ d : Chart n X, ∀ z ∈ d.val.target, ContDiffAt ℝ 2 (v ∘ d.val.symm) z) →
    LocallyHolderHessian n (1/2) v →
    (∀ d : Chart n X, ∀ z ∈ d.val.target,
      (metricMatrix q d z + chartLevi v d z).PosDef ∧
      Real.log ((metricMatrix q d z + chartLevi v d z).det.re /
        (metricMatrix q d z).det.re) = L (d.val.symm z)) →
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ v)

include hreg

example (hp : IsKahler p) :
    ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR, (∀ x, 0 < ρ x) →
      ∃ (q : ↥(closedForms n X)) (k : ℝ), IsKahler q ∧
        classOf n X q = classOf n X b ∧ 0 < k ∧ ∀ x, relativeDet hp q x = k * ρ x :=
  prescribed_of_holder_regular hp hreg

example (hp : IsKahler p) :
    ∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (F : FunR),
      (∫ x, (Real.exp (F x) - 1) ∂μ(hb)) = 0 →
      ∃! u : FunR, sSup (Set.range ⇑u) = 0 ∧ IsKahler (b + ddC n X u) ∧
        ∀ x, relativeDet hb (b + ddC n X u) x = Real.exp (F x) :=
  normalized_of_holder_regular hp hreg

example (hp : IsKahler p) (ha : IsNef n X (classOf n X α))
    (hv : 0 < topPowerIntegral hp α) :
    let M := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let t := topPowerIntegral hp α / ((n : ℝ) * M)
    0 < M ∧ 0 < t ∧ HasLocalRealization hp α t :=
  ratio_realization_of_holder_regular hp ha hv hreg

-- For compatible data use the background itself as reference. Taking
-- the logarithm recovers the prescribed smooth function pointwise.
example (hp : IsKahler p) (F : FunR)
    (hm : (∫ x, (Real.exp (F x) - 1) ∂μ(hp)) = 0) :
    ∃ u : FunR, sSup (Set.range ⇑u) = 0 ∧ IsKahler (p + ddC n X u) ∧
      ∀ x, Real.log (relativeDet hp (p + ddC n X u) x) = F x := by
  obtain ⟨u, ⟨hu, hq, he⟩, _⟩ := normalized_of_holder_regular hp hreg p hp F hm
  exact ⟨u, hu, hq, fun x ↦ by rw [he, Real.log_exp]⟩

-- Keep the exact mass coefficient when eliminating the local realization.
example (hp : IsKahler p) (ha : IsNef n X (classOf n X α))
    (hv : 0 < topPowerIntegral hp α) :
    ∃ t : ℝ, 0 < t ∧ HasLocalRealization hp α t ∧
      t * ((n : ℝ) * mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))) =
        topPowerIntegral hp α := by
  obtain ⟨hM, ht, hreal⟩ := ratio_realization_of_holder_regular hp ha hv hreg
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  exact ⟨_, ht, hreal, div_mul_cancel₀ _ (mul_pos hn hM).ne'⟩

assert_no_sorry KAWA.Elliptic.prescribed_of_holder_regular
assert_no_sorry KAWA.Elliptic.normalized_of_holder_regular
assert_no_sorry KAWA.Elliptic.ratio_realization_of_holder_regular
#print axioms KAWA.Elliptic.prescribed_of_holder_regular
#print axioms KAWA.Elliptic.normalized_of_holder_regular
#print axioms KAWA.Elliptic.ratio_realization_of_holder_regular

end KAWA.Elliptic
