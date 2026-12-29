module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # Conditional density, normalized equation, and mass realization -/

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

example (hp : IsKahler p)
    (x₀ : X)
    (hB : ∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (F : FunR),
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        ∃ W : Set V, IsOpen W ∧ z ∈ W ∧ W ⊆ e.val.target ∧
          ∀ m : ℕ, 0 < m → ∃ C : ℝ,
            ∀ s ∈ Icc (0 : ℝ) 1, ∀ (k : ℝ) (u : FunR), 0 < k → u x₀ = 0 →
              IsKahler (b + ddC n X u) →
              (∀ x, relativeDet hb (b + ddC n X u) x = k * Real.exp (s * F x)) →
              ∀ y ∈ W, ‖iteratedFDeriv ℝ m (u ∘ e.val.symm) y‖ ≤ C)
    (hreg : ∀ (q : ↥(closedForms n X)) (_ : IsKahler q) (F : FunR) (u : X → ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) →
      (∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix q j z + chartLevi u j z).PosDef ∧
        Real.log ((metricMatrix q j z + chartLevi u j z).det.re /
          (metricMatrix q j z).det.re) = F (j.val.symm z)) →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ u) :
    ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x :=
  prescribed_of_bounds_regular hp x₀ hB hreg

example (hp : IsKahler p)
    (x₀ : X)
    (hB : ∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (F : FunR),
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        ∃ W : Set V, IsOpen W ∧ z ∈ W ∧ W ⊆ e.val.target ∧
          ∀ m : ℕ, 0 < m → ∃ C : ℝ,
            ∀ s ∈ Icc (0 : ℝ) 1, ∀ (k : ℝ) (u : FunR), 0 < k → u x₀ = 0 →
              IsKahler (b + ddC n X u) →
              (∀ x, relativeDet hb (b + ddC n X u) x = k * Real.exp (s * F x)) →
              ∀ y ∈ W, ‖iteratedFDeriv ℝ m (u ∘ e.val.symm) y‖ ≤ C)
    (hreg : ∀ (q : ↥(closedForms n X)) (_ : IsKahler q) (F : FunR) (u : X → ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) →
      (∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix q j z + chartLevi u j z).PosDef ∧
        Real.log ((metricMatrix q j z + chartLevi u j z).det.re /
          (metricMatrix q j z).det.re) = F (j.val.symm z)) →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ u) :
    ∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (F : FunR),
      (∫ x, (Real.exp (F x) - 1) ∂μ(hb)) = 0 →
      ∃! u : FunR, sSup (Set.range ⇑u) = 0 ∧ IsKahler (b + ddC n X u) ∧
        ∀ x, relativeDet hb (b + ddC n X u) x = Real.exp (F x) :=
  normalized_of_bounds_regular hp x₀ hB hreg

example (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (x₀ : X)
    (hB : ∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (F : FunR),
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        ∃ W : Set V, IsOpen W ∧ z ∈ W ∧ W ⊆ e.val.target ∧
          ∀ m : ℕ, 0 < m → ∃ C : ℝ,
            ∀ s ∈ Icc (0 : ℝ) 1, ∀ (k : ℝ) (u : FunR), 0 < k → u x₀ = 0 →
              IsKahler (b + ddC n X u) →
              (∀ x, relativeDet hb (b + ddC n X u) x = k * Real.exp (s * F x)) →
              ∀ y ∈ W, ‖iteratedFDeriv ℝ m (u ∘ e.val.symm) y‖ ≤ C)
    (hreg : ∀ (q : ↥(closedForms n X)) (_ : IsKahler q) (F : FunR) (u : X → ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) →
      (∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix q j z + chartLevi u j z).PosDef ∧
        Real.log ((metricMatrix q j z + chartLevi u j z).det.re /
          (metricMatrix q j z).det.re) = F (j.val.symm z)) →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ u) :
    let M := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let t := topPowerIntegral hp α / ((n : ℝ) * M)
    0 < M ∧ 0 < t ∧ HasLocalRealization hp α t :=
  ratio_realization_of_bounds_regular hp ha hv x₀ hB hreg

-- A caller can retain the exact mass coefficient in the same realization.
example (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (x₀ : X)
    (hB : ∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (F : FunR),
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        ∃ W : Set V, IsOpen W ∧ z ∈ W ∧ W ⊆ e.val.target ∧
          ∀ m : ℕ, 0 < m → ∃ C : ℝ,
            ∀ s ∈ Icc (0 : ℝ) 1, ∀ (k : ℝ) (u : FunR), 0 < k → u x₀ = 0 →
              IsKahler (b + ddC n X u) →
              (∀ x, relativeDet hb (b + ddC n X u) x = k * Real.exp (s * F x)) →
              ∀ y ∈ W, ‖iteratedFDeriv ℝ m (u ∘ e.val.symm) y‖ ≤ C)
    (hreg : ∀ (q : ↥(closedForms n X)) (_ : IsKahler q) (F : FunR) (u : X → ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) →
      (∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix q j z + chartLevi u j z).PosDef ∧
        Real.log ((metricMatrix q j z + chartLevi u j z).det.re /
          (metricMatrix q j z).det.re) = F (j.val.symm z)) →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ u) :
    ∃ t : ℝ, 0 < t ∧ HasLocalRealization hp α t ∧
      t * ((n : ℝ) * mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))) =
        topPowerIntegral hp α := by
  obtain ⟨hM, ht, hreal⟩ := ratio_realization_of_bounds_regular hp ha hv x₀ hB hreg
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  exact ⟨_, ht, hreal, div_mul_cancel₀ _ (mul_pos hn hM).ne'⟩

assert_no_sorry KAWA.Elliptic.prescribed_of_bounds_regular
#print axioms KAWA.Elliptic.prescribed_of_bounds_regular
assert_no_sorry KAWA.Elliptic.normalized_of_bounds_regular
#print axioms KAWA.Elliptic.normalized_of_bounds_regular
assert_no_sorry KAWA.Elliptic.ratio_realization_of_bounds_regular
#print axioms KAWA.Elliptic.ratio_realization_of_bounds_regular

end KAWA.Elliptic
