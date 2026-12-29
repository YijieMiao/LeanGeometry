module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-! # Local uniform coercivity from the Hessian at zero

A tube around the product of the origin and the unit sphere controls the
base point and the lower bound simultaneously. This also applies when the
unit sphere is empty. -/

public section
namespace KAWA.Elliptic

open Set Metric
open scoped ContDiff Topology

/-- A positive definite Hessian at the origin has a uniform positive
quadratic lower bound throughout some closed ball about the origin. -/
theorem hessian_coercive_near_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Ψ : V → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hp : ∀ B : V, B ≠ 0 → 0 < fderiv ℝ (fderiv ℝ Ψ) 0 B B) :
    ∃ (lam ε : ℝ), 0 < lam ∧ 0 < ε ∧ ∀ A : V, ‖A‖ ≤ ε →
      ∀ B : V, lam * ‖B‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ Ψ) A B B := by
  let H := fderiv ℝ (fderiv ℝ Ψ)
  have hH : ContDiff ℝ ∞ H :=
    (hΨ.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  let D : Set ((ℝ × V) × V) := {z | z.1.1 < H z.1.2 z.2 z.2}
  have ho : IsOpen D :=
    isOpen_lt continuous_fst.fst
      (((hH.continuous.comp continuous_fst.snd).clm_apply continuous_snd).clm_apply continuous_snd)
  have hs : ({0} : Set (ℝ × V)) ×ˢ sphere (0 : V) 1 ⊆ D := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    change a = 0 at ha
    subst a
    apply hp b
    have hb' : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp hb
    exact norm_ne_zero_iff.mp (hb'.trans_ne one_ne_zero)
  obtain ⟨U,S,hU,_,hz,hS,hUS⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0 : V) 1) ho hs
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hz (mem_singleton 0)))
  have hpos : 0 < r / 2 := half_pos hr
  refine ⟨r / 2,r / 2,hpos,hpos,fun A hA B ↦ ?_⟩
  by_cases hB : B = 0
  · simp [hB]
  have hmem : (r / 2,A) ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_of_nonneg hpos.le]
    exact max_lt (half_lt_self hr) (hA.trans_lt (half_lt_self hr))
  let b := ‖B‖⁻¹ • B
  have hb : b ∈ sphere (0 : V) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hB)
  have hlt : r / 2 < H A b b := hUS (a := ((r / 2,A),b)) ⟨hmem,hS hb⟩
  have hscale : ‖B‖ • b = B := smul_inv_smul₀ (norm_ne_zero_iff.mpr hB) B
  calc
    r / 2 * ‖B‖ ^ 2 ≤ H A b b * ‖B‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)
    _ = H A (‖B‖ • b) (‖B‖ • b) := by
      rw [map_smul (H A) ‖B‖ b, smul_apply, map_smul (H A b) ‖B‖ b, smul_eq_mul, smul_eq_mul]
      ring
    _ = fderiv ℝ (fderiv ℝ Ψ) A B B := by rw [hscale]

end KAWA.Elliptic
