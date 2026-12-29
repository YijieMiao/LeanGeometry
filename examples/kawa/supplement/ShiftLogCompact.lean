module

public import ShiftLog
import Mathlib.Topology.MetricSpace.Holder

/-!
# Moving log determinant ratios on compact metric cylinders

For the graph of ordinary Hölder differences, continuity of the base
matrix follows from its graph lifts. No separate compactness of the
matrix image or lower bound on its determinant is required.
-/

public section
namespace LeanGeometry.holderGraph
open Filter Set
open scoped Topology ContDiff ENNReal Matrix.Norms.Elementwise ComplexOrder

variable {P : Type*} [MetricSpace P] {n : ℕ} {α : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}
local notation "G" => (holderGraph (Prod.fst : P × P → P) Prod.snd
  (fun q : P × P => dist (Prod.fst q) (Prod.snd q) ^ α))
local notation "M" => Matrix (Fin n) (Fin n) ℂ

set_option maxHeartbeats 1250000

private theorem value_continuous (ha : 0 < α) (u : G) :
    Continuous (fun p => u.val.1 p) := by
  let β : NNReal := ⟨α,ha.le⟩
  have hβ : 0 < β := ha
  have h : HolderWith ‖u‖₊ β (fun p => u.val.1 p) := by
    intro p q
    have hd : ‖u.val.1 p - u.val.1 q‖ ≤ ‖u‖ * dist p q ^ α := by
      by_cases hp : p = q
      · simp [hp, Real.zero_rpow ha.ne']
      have hr := Real.rpow_pos_of_pos (dist_pos.mpr hp) α
      have hq : ‖(u.val.1 p - u.val.1 q) / dist p q ^ α‖ ≤ ‖u‖ :=
        ((norm_le_iff u (norm_nonneg _)).mp le_rfl).2 (p,q)
      rw [norm_div,Real.norm_of_nonneg hr.le] at hq
      exact (div_le_iff₀ hr).mp hq
    rw [edist_dist,edist_dist,dist_eq_norm]
    have he := ENNReal.ofReal_le_ofReal hd
    rw [ENNReal.ofReal_mul (norm_nonneg _), ← coe_nnNorm u, ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg ha.le] at he
    exact he
  exact h.continuous hβ

private theorem compact_entries (A : E → P → M)
    (hA : ∀ l : M →L[ℝ] ℝ, ∃ u : E → G, ContDiffAt ℝ ∞ u x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = l (A x p)) :
    ∀ i j, (∃ u : E → G, ContDiffAt ℝ ∞ u x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = (A x p i j).re) ∧
      (∃ v : E → G, ContDiffAt ℝ ∞ v x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, (v x).val.1 p = (A x p i j).im) := by
  intro i j
  let e : M →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  exact ⟨hA (Complex.reCLM.comp e), hA (Complex.imCLM.comp e)⟩

private theorem compact_matrix [CompactSpace P] (ha : 0 < α) (A : E → P → M)
    (hA : ∀ l : M →L[ℝ] ℝ, ∃ u : E → G, ContDiffAt ℝ ∞ u x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = l (A x p)) : IsCompact (range (A x₀)) := by
  apply isCompact_range
  apply continuous_matrix
  intro i j
  obtain ⟨⟨u,_,hu⟩,⟨v,_,hv⟩⟩ := compact_entries A hA i j
  have he : (fun p => A x₀ p i j) =
      fun p => ((u x₀).val.1 p : ℂ) + ((v x₀).val.1 p : ℂ) * Complex.I := by
    funext p
    rw [hu.self_of_nhds,hv.self_of_nhds,Complex.re_add_im]
  rw [he]
  exact (Complex.continuous_ofReal.comp (value_continuous ha (u x₀))).add
    ((Complex.continuous_ofReal.comp (value_continuous ha (v x₀))).mul continuous_const)

/-- For two positive definite matrix families at the base point, component
lifts alone give compact images and uniform positivity. The parameter
neighbourhood works simultaneously for all points of the compact domain. -/
theorem exists_shift_log_compact [CompactSpace P] (ha : 0 < α) (A B : E → P → M)
    (hAp : ∀ p, (A x₀ p).PosDef) (hBp : ∀ p, (B x₀ p).PosDef)
    (hAh : ∀ᶠ x in 𝓝 x₀, ∀ p, (A x p).IsHermitian)
    (hBh : ∀ᶠ x in 𝓝 x₀, ∀ p, (B x p).IsHermitian)
    (hA : ∀ l : M →L[ℝ] ℝ, ∃ u : E → G, ContDiffAt ℝ ∞ u x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = l (A x p))
    (hB : ∀ l : M →L[ℝ] ℝ, ∃ u : E → G, ContDiffAt ℝ ∞ u x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = l (B x p)) :
    ∃ F : E → G, ContDiffAt ℝ ∞ F x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, (A x p).PosDef ∧ (B x p).PosDef ∧
        (F x).val.1 p = Real.log ((B x p).det.re / (A x p).det.re) :=
  exists_shift_log_posDef A B (compact_matrix ha A hA) (compact_matrix ha B hB)
    hAp hBp hAh hBh (compact_entries A hA) (compact_entries B hB)

end LeanGeometry.holderGraph
