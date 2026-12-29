module

public import FiniteCutoffs
import Mathlib.Util.AssertNoSorry

/-!
# Using the finite cutoff estimate

An independent call fixes every quantifier in the localization result.
As a client, sum the local residuals at any common manifold point to
control the global pointwise error relative to the original source norm.
-/

public section
namespace KAWA
open Set Filter LeanGeometry Cutoff
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal Matrix.Norms.Elementwise Topology Manifold ContDiff

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {S : ℝ} {w : ℝ → ↥(closedForms n X)} {s : Finset X}
  {K : X → Set (Fin n → ℂ)} {e : X → Chart n X} {α : ℝ≥0}
local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)

variable [DecidableEq ι] [Nonempty ι]
set_option maxHeartbeats 2500000

assert_no_sorry exists_finite_chart_cutoff_control

example (L : EU ≃L[ℝ] V)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hk : ∀ i, K i ⊆ (e i).val.target)
    (hw : SmoothMetricFamily w S) (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (ha : 0 < α) (hl : α < 1) :
    ∃ (i : X → ↥s) (c : X → EU) (b r : X → ℝ≥0),
      (∀ x, x ∈ (e (i x)).val.source ∧ (e (i x)).val x ∈ interior (K (i x)) ∧
        L (c x) = (e (i x)).val x ∧ 0 < r x ∧ r x < b x ∧ b x ≤ 1 ∧
        L '' Metric.closedBall (c x) (b x : ℝ) ⊆ K (i x)) ∧
    ∃ (q : Finset X) (ρ : ↥q → X → ℝ) (χ : ↥q → EU → ℝ),
      (∀ j, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (ρ j)) ∧ (∀ j x, 0 ≤ ρ j x) ∧
      (∀ x, ∑ j, ρ j x = 1) ∧
      (∀ j x, x ∈ tsupport (ρ j) → x ∈ (e (i j)).val.source ∧
        L.symm ((e (i j)).val x) ∈ Metric.ball (c j) (r j : ℝ)) ∧
      (∀ j, ContDiff ℝ ∞ (χ j) ∧ tsupport (χ j) ⊆ Metric.ball (c j) (r j : ℝ) ∧
        (∀ y, L y ∈ (e (i j)).val.target → χ j y = ρ j ((e (i j)).val.symm (L y))) ∧
        (∀ y, L y ∉ (e (i j)).val.target → χ j y = 0)) ∧
      ∃ H : ℝ≥0, ∀ ε : ℝ≥0, 0 < ε → ∃ τ : ℝ≥0, 0 < τ ∧ τ ≤ 1 ∧
        (∀ j : ↥q, τ ≤ b j ^ 2) ∧
        ∀ t ≤ τ, ∀ f : ↥(chartForcing s e K (α : ℝ)),
          ∃ u : ↥q → ℝ → EU → ℝ, ∀ j : ↥q,
            let A := fun z y ↦ complexHeatMatrix L (metricMatrix (w z) (e (i j)) (L y))
            let g := fun p : ParabolicPoint EU ↦ f.val.1
              ((e (i j)).val.symm (L p.space), projIcc 0 1 zero_le_one p.time)
            u j 0 = 0 ∧ IsParabolicC2On (cylinder (c j) (b j) t) (u j) ∧
            (∀ p ∈ cylinder (c j) (b j) t, HasDerivAt (fun z ↦ u j z p.space)
              (matrixLap (A p.time p.space) (fderiv ℝ (fderiv ℝ (u j p.time)) p.space)
                + g p) p.time) ∧
            eParabolicC2HolderGaugeOn α (cylinder (c j) (b j) t) (u j) ≤ ↑(H * ‖f‖₊) ∧
            Controlled α (ε * ‖f‖₊) (cylinder (c j) (r j) t) (lower (u j)) ∧
            Controlled α (ε * ‖f‖₊) (cylinder (c j) (r j) t) (fun p ↦
              χ j p.space * g p - (deriv (fun z ↦ χ j p.space * u j z p.space) p.time -
                matrixLap (A p.time p.space)
                  (fderiv ℝ (fderiv ℝ (χ j * u j p.time)) p.space))) :=
  exists_finite_chart_cutoff_control L hc hk hw hS hp ha hl

open scoped Classical

private theorem sum_cutoff_errors {I : Type*} [Fintype I]
    (d : ℝ≥0) (ρ R : I → ℝ) (v : ℝ) (hρ : ∑ i, ρ i = 1)
    (h : ∀ i, ‖ρ i * v - R i‖ ≤ d) :
    ‖v - ∑ i, R i‖ ≤ (Fintype.card I : ℝ≥0) * d := by
  calc
    _ = ‖∑ i, (ρ i * v - R i)‖ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hρ, one_mul]
    _ ≤ ∑ _i : I, (d : ℝ) := (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ ↦ h i))
    _ = _ := by simp

/-- Summing the localized heat responses gives the prescribed right-hand
side up to any fixed relative error in the global supremum norm. At this
stage the responses are evaluated only over the closed supports. -/
theorem exists_chart_cutoff_sum_bound (L : EU ≃L[ℝ] V)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hk : ∀ i, K i ⊆ (e i).val.target)
    (hw : SmoothMetricFamily w S) (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (ha : 0 < α) (hl : α < 1) :
    ∃ (q : Finset X) (i : ↥q → ↥s) (ρ : ↥q → X → ℝ) (χ : ↥q → EU → ℝ),
      (∀ j, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (ρ j)) ∧
      (∀ j x, 0 ≤ ρ j x) ∧ (∀ x, ∑ j, ρ j x = 1) ∧
      (∀ j x, x ∈ tsupport (ρ j) → x ∈ (e (i j)).val.source) ∧
      (∀ j, ContDiff ℝ ∞ (χ j) ∧ ∀ y, L y ∈ (e (i j)).val.target →
        χ j y = ρ j ((e (i j)).val.symm (L y))) ∧
      ∀ ε : ℝ≥0, 0 < ε → ∃ τ : ℝ≥0, 0 < τ ∧ τ ≤ 1 ∧
        ∀ f : ↥(chartForcing s e K (α : ℝ)), ∃ u : ↥q → ℝ → EU → ℝ,
          (∀ j, u j 0 = 0) ∧ ∀ x : X, ∀ t ∈ Icc (0 : ℝ) (τ : ℝ),
            let R := fun j : ↥q ↦
              let y := L.symm ((e (i j)).val x)
              let A := complexHeatMatrix L (metricMatrix (w t) (e (i j)) (L y))
              if x ∈ tsupport (ρ j) then
                deriv (fun z ↦ χ j y * u j z y) t -
                  matrixLap A (fderiv ℝ (fderiv ℝ (χ j * u j t)) y)
              else 0
            ‖f.val.1 (x, projIcc 0 1 zero_le_one t) - ∑ j, R j‖ ≤ ε * ‖f‖₊ := by
  obtain ⟨i, c, b, r, _, q, ρ, χ, hρ, hn, hsum, hs, hχ, _, h⟩ :=
    exists_finite_chart_cutoff_control L hc hk hw hS hp ha hl
  refine ⟨q, fun j ↦ i j, ρ, χ, hρ, hn, hsum, fun j x hx ↦ (hs j x hx).1,
    fun j ↦ ⟨(hχ j).1, (hχ j).2.2.1⟩, ?_⟩
  intro ε hε
  let N := (Fintype.card ↥q : ℝ≥0)
  let δ := ε / (N + 1)
  obtain ⟨τ, hτ, h1, _, hu⟩ := h δ (by unfold δ; positivity)
  refine ⟨τ, hτ, h1, ?_⟩
  intro f
  obtain ⟨u, hsol⟩ := hu τ le_rfl f
  refine ⟨u, fun j ↦ (hsol j).1, ?_⟩
  intro x t ht R
  let v := f.val.1 (x, projIcc 0 1 zero_le_one t)
  have he (j : ↥q) : ‖ρ j x * v - R j‖ ≤ ((δ * ‖f‖₊ : ℝ≥0) : ℝ) := by
    by_cases hx : x ∈ tsupport (ρ j)
    · let y := L.symm ((e (i j)).val x)
      have hy : L y = (e (i j)).val x := L.apply_symm_apply _
      have hz : (e (i j)).val.symm (L y) = x := by rw [hy, (e (i j)).val.left_inv (hs j x hx).1]
      have hw' : χ j y = ρ j x := by
        rw [(hχ j).2.2.1 y (hy.symm ▸ (e (i j)).val.map_source (hs j x hx).1), hz]
      have hm : parabolicPoint t y ∈ cylinder (c j) (r j) τ :=
        ⟨ht, Metric.ball_subset_closedBall (hs j x hx).2⟩
      have hlocal := (hsol j).2.2.2.2.2.1 _ hm
      simp only [parabolicPoint_space, parabolicPoint_time, hz] at hlocal
      unfold R
      rw [ite_eq_left hx, ← hw']
      exact hlocal
    · have hz : ρ j x = 0 := Function.notMem_support.mp (fun h ↦ hx (subset_tsupport _ h))
      simp only [hz, R, ite_eq_right hx, zero_mul, sub_self, norm_zero]
      exact NNReal.coe_nonneg _
  refine (sum_cutoff_errors (δ * ‖f‖₊) (fun j ↦ ρ j x) R v (hsum x) he).trans ?_
  have hδ : N * δ ≤ ε := calc
    _ ≤ (N + 1) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) δ.coe_nonneg
    _ = ε := by unfold δ; rw [mul_div_cancel₀ _ (by positivity)]
  exact_mod_cast (show N * (δ * ‖f‖₊) ≤ ε * ‖f‖₊ by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδ (by positivity))

assert_no_sorry exists_chart_cutoff_sum_bound

end KAWA
