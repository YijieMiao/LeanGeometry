module

public import GlobalDefects
import Mathlib.Util.AssertNoSorry

/-!
# Independent calls for the finite heat construction

Sum the full forcing-graph errors before restricting the equation in
time. One contraction factor works for all data and all shorter slabs.
-/

public section
namespace KAWA.GlobalDefectsClient

open Set Cutoff LeanGeometry
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal Matrix.Norms.Elementwise Manifold ContDiff Classical

set_option maxHeartbeats 3000000

assert_no_sorry KAWA.cutoffHeatValue
assert_no_sorry KAWA.exists_global_chart_defects

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {S : ℝ} {w : ℝ → ↥(closedForms n X)} {s : Finset X}
  {K : X → Set (Fin n → ℂ)} {e : X → Chart n X} {α : ℝ≥0}

local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "G" => (chartForcing s e K (α : ℝ))

example (L : EU ≃L[ℝ] V) (a : Chart n X) (χ : EU → ℝ) (u : ℝ → EU → ℝ) (x : X) (t : ℝ) :
    cutoffHeatValue L w a χ u x t =
      let y := L.symm (a.val x)
      let A := complexHeatMatrix L (metricMatrix (w t) a (L y))
      if x ∈ a.val.source then
        deriv (fun z ↦ χ y * u z y) t -
          matrixLap A (fderiv ℝ (fderiv ℝ (χ * u t)) y)
      else 0 := rfl

variable [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  [DecidableEq ι] [Nonempty ι]

example (L : EU ≃L[ℝ] V)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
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
      ∃ H : ℝ≥0, ∀ η : ℝ, 0 < η →
      ∃ (ε : ℝ≥0) (R : ↥q → ℝ), 0 < ε ∧ (ε : ℝ) ≤ η ∧
        (∀ j, 0 ≤ R j) ∧ (∑ j, R j) < η ∧ (∑ j, R j) < 1 ∧
      ∃ τ : ℝ≥0, 0 < τ ∧ τ ≤ 1 ∧
        (∀ j : ↥q, τ ≤ b j ^ 2) ∧
        ∀ t ≤ τ, ∀ f : ↥(chartForcing s e K (α : ℝ)),
          ∃ (u : ↥q → ℝ → EU → ℝ) (d : ↥q → ↥G), ∀ j : ↥q,
            let A := fun z y ↦ complexHeatMatrix L (metricMatrix (w z) (e (i j)) (L y))
            let g := fun p : ParabolicPoint EU ↦ f.val.1
              ((e (i j)).val.symm (L p.space), projIcc 0 1 zero_le_one p.time)
            u j 0 = 0 ∧ IsParabolicC2On (cylinder (c j) (b j) t) (u j) ∧
            (∀ p ∈ cylinder (c j) (b j) t, HasDerivAt (fun z ↦ u j z p.space)
              (matrixLap (A p.time p.space) (fderiv ℝ (fderiv ℝ (u j p.time)) p.space)
                + g p) p.time) ∧
            eParabolicC2HolderGaugeOn α (cylinder (c j) (b j) t) (u j) ≤ ↑(H * ‖f‖₊) ∧
            Controlled α (ε * ‖f‖₊) (cylinder (c j) (r j) t) (lower (u j)) ∧
            ‖d j‖ ≤ R j * ‖f‖ ∧
            (∀ x ∉ tsupport (ρ j), ∀ v : ↥J, (d j).val.1 (x,v) = 0) ∧
            ∀ x, ∀ v : ↥J, v.val ≤ t →
              cutoffHeatValue L w (e (i j)) (χ j) (u j) x v.val =
                ρ j x * f.val.1 (x,v) + (d j).val.1 (x,v) :=
  exists_global_chart_defects L hc hK hw hS hp ha hl

/-- The single summed defect has small full graph norm. Its relation to
the sum of actual local heat responses holds on the entire short slab. -/
theorem exists_summed_global_defect (L : EU ≃L[ℝ] V)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hw : SmoothMetricFamily w S) (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (ha : 0 < α) (hl : α < 1) :
    ∃ (q : Finset X) (i : ↥q → ↥s) (χ : ↥q → EU → ℝ)
      (c : ↥q → EU) (b : ↥q → ℝ≥0) (H : ℝ≥0),
      (∀ j, ContDiff ℝ ∞ (χ j) ∧ tsupport (χ j) ⊆ Metric.ball (c j) (b j : ℝ)) ∧
      ∀ η : ℝ, 0 < η → ∃ (κ : ℝ) (τ : ℝ≥0), 0 ≤ κ ∧ κ < 1 ∧ κ < η ∧ 0 < τ ∧ τ ≤ 1 ∧
        ∀ t ≤ τ, ∀ f : ↥G, ∃ (u : ↥q → ℝ → EU → ℝ) (d : ↥G),
          ‖d‖ ≤ κ * ‖f‖ ∧
          (∀ j, u j 0 = 0 ∧ IsParabolicC2On (cylinder (c j) (b j) t) (u j) ∧
            eParabolicC2HolderGaugeOn α (cylinder (c j) (b j) t) (u j) ≤ ↑(H * ‖f‖₊)) ∧
          ∀ x, ∀ v : ↥J, v.val ≤ t →
            ∑ j, cutoffHeatValue L w (e (i j)) (χ j) (u j) x v.val =
              f.val.1 (x,v) + d.val.1 (x,v) := by
  obtain ⟨i,c,b,r,hb,q,ρ,χ,_,_,hρ,_,hχ,H,h⟩ :=
    exists_global_chart_defects L hc hK hw hS hp ha hl
  refine ⟨q,fun j ↦ i j,χ,fun j ↦ c j,fun j ↦ b j,H,?_,?_⟩
  · intro j
    have hle : (r j : ℝ) ≤ b j := by exact_mod_cast (hb j).2.2.2.2.1.le
    exact ⟨(hχ j).1,(hχ j).2.1.trans (Metric.ball_subset_ball hle)⟩
  intro η hη
  obtain ⟨_,R,_,_,hR,hη',h1,τ,hτ,ht,_,hsol⟩ := h η hη
  refine ⟨∑ j, R j,τ,Finset.sum_nonneg (fun j _ ↦ hR j),h1,hη',hτ,ht,?_⟩
  intro t htt f
  obtain ⟨u,d,he⟩ := hsol t htt f
  refine ⟨u,∑ j, d j,?_,?_,?_⟩
  · rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (he j).2.2.2.2.2.1)
  · exact fun j ↦ ⟨(he j).1,(he j).2.1,(he j).2.2.2.1⟩
  intro x v hv
  let ev : ↥G →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ y.val.1 (x,v)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hp' (j : ↥q) :
      cutoffHeatValue L w (e (i j)) (χ j) (u j) x v.val =
        ρ j x * f.val.1 (x,v) + ev (d j) := (he j).2.2.2.2.2.2.2 x v hv
  simp only [hp', Finset.sum_add_distrib, ← Finset.sum_mul, hρ, one_mul]
  rw [← map_sum]
  rfl

assert_no_sorry KAWA.GlobalDefectsClient.exists_summed_global_defect

end KAWA.GlobalDefectsClient
