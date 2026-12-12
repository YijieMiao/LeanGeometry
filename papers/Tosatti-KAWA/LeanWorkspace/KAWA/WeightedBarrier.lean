module

public import LeanWorkspace.KAWA.BarrierHessian
public import LeanWorkspace.KAWA.Nef
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # The weighted barrier in the proof of Proposition 4.15, KAWA p. 34

The matrix inference at the endpoint requires a nonnegative coefficient
of the nef approximant. We apply it at μ = min 1 ν. The local counterexample
concerns the two pointwise inequalities, not the potential conclusion.
-/
public section
namespace KAWA
open Matrix Filter Set
open scoped Manifold ContDiff ComplexOrder MatrixOrder Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ χ : ↥(closedForms n X)} {ψ : X → ℝ} {U : Set X} {T ε ν : ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- For every ν > 1 the stated hypotheses on two Hessians at a point
allow the weighted form to vanish. Neither lower bound then holds,
even at the central time in (4.5). -/
theorem printed_weighted_matrix_counterexample (hν : 1 < ν) :
    let H := (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let A := H
    let ε : ℝ := 1
    let P := (0 : Matrix (Fin 1) (Fin 1) ℂ)
    let R := (ν - 1)⁻¹ • H
    H.PosDef ∧ A.PosDef ∧ 0 < ε ∧ P.IsHermitian ∧ R.IsHermitian ∧
      ε • H ≤ A + P ∧ (-(ν * ε)) • H ≤ A + R ∧
      ¬ ((ν ^ 2 * ε) • H ≤ A + (ν • P + (1 - ν) • R)) ∧
      ¬ ((ν ^ 2 * ε / 2) • H ≤ A + (ν • P + (1 - ν) • R)) := by
  intro H A ε P R
  have hH : H.PosDef := PosDef.one
  have hε : 0 < ε := one_pos
  have hp : 0 < ν := zero_lt_one.trans hν
  have hR : R.PosDef := hH.smul (inv_pos.mpr (sub_pos.mpr hν))
  have hzero : A + (ν • P + (1 - ν) • R) = 0 := by
    unfold A P R
    rw [smul_zero, zero_add, ← neg_sub ν 1, neg_smul, smul_inv_smul₀
      (sub_pos.mpr hν).ne', add_neg_cancel]
  have hfail (a : ℝ) (ha : 0 < a) : ¬ a • H ≤ A + (ν • P + (1 - ν) • R) := by
    rw [hzero]
    intro h
    have he := le_antisymm h (hH.smul ha).posSemidef.nonneg
    have hd := (hH.smul ha).diag_pos (i := 0)
    rw [he, Matrix.zero_apply] at hd
    exact lt_irrefl _ hd
  have hpos := mul_pos (sq_pos_of_pos hp) hε
  refine ⟨hH, hH, hε, isHermitian_zero, hR.isHermitian, ?_, ?_, hfail _ hpos,
    hfail _ (half_pos hpos)⟩
  · simp only [A, P, ε, one_smul, add_zero, le_refl]
  · rw [neg_smul, neg_le_iff_add_nonneg]
    exact add_nonneg (add_nonneg hH.posSemidef.nonneg hR.posSemidef.nonneg)
      (hH.smul (mul_pos hp hε)).posSemidef.nonneg

private theorem smul_mono_matrix {m : ℕ} {B D : Matrix (Fin m) (Fin m) ℂ}
    {a : ℝ} (h : B ≤ D) (ha : 0 ≤ a) : a • B ≤ a • D := by
  rw [← sub_nonneg, ← smul_sub]
  exact ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).smul ha).nonneg

/-- The estimate at T under precisely the sign condition on the weights. -/
theorem weighted_matrix_lower {m : ℕ} {H A P R : Matrix (Fin m) (Fin m) ℂ}
    (hν : 0 < ν) (hν' : ν ≤ 1)
    (hP : ε • H ≤ A + P) (hR : (-(ν * ε)) • H ≤ A + R) :
    (ν ^ 2 * ε) • H ≤ A + (ν • P + (1 - ν) • R) := by
  have h := add_le_add (smul_mono_matrix hP hν.le)
    (smul_mono_matrix hR (sub_nonneg.mpr hν'))
  refine le_trans ?_ (h.trans_eq ?_)
  · exact le_of_eq (by module)
  · module

private theorem levi_weighted {f g : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (a b : ℝ) :
    leviMatrix (fderiv ℝ (fderiv ℝ (a • f + b • g)) z) =
      a • leviMatrix (fderiv ℝ (fderiv ℝ f) z) +
      b • leviMatrix (fderiv ℝ (fderiv ℝ g) z) := by
  have h₁ : ContDiffAt ℝ 2 (a • f) z := hf.const_smul a
  have h₂ : ContDiffAt ℝ 2 (b • g) z := hg.const_smul b
  have he : fderiv ℝ (a • f + b • g) =ᶠ[𝓝 z] fderiv ℝ (a • f) + fderiv ℝ (b • g) := by
    filter_upwards [h₁.eventually (by simp), h₂.eventually (by simp)] with y hy hy'
    exact fderiv_add (hy.differentiableAt two_ne_zero) (hy'.differentiableAt two_ne_zero)
  rw [he.fderiv_eq, fderiv_add
    (h₁.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
    (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt_one]
  rw [fderiv_const_smul_field a, fderiv_const_smul_field b,
    fderiv_const_smul (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one a,
    fderiv_const_smul (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one b]
  refine Matrix.ext fun i j ↦ ?_
  apply Complex.ext <;>
    simp only [leviMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      leviValue, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      _root_.add_apply, _root_.smul_apply, smul_eq_mul] <;> ring

/-- The nef approximant and both estimates for the actual weighted Hessian,
with μ = min 1 ν. Only the values and derivatives of ψ on U matter. -/
theorem weighted_barrier_of_nef (h₀ : IsKahler w₀)
    (hnef : IsNef n X (classOf n X (w₀ + T • χ))) (hε : 0 < ε)
    (hψ : ∀ x ∈ U, ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ ψ x)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
      ε • metricMatrix w₀ e z ≤ metricMatrix (w₀ + T • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ (ψ ∘ e.val.symm)) z))
    (hν : 0 < ν) :
    let μ := min 1 ν
    ∃ ρ : FunR, IsKahler (w₀ + T • χ + ddC n X ρ + (μ * ε) • w₀) ∧
      let f := fun x ↦ μ * ψ x + (1 - μ) * ρ x
      (∀ x ∈ U, ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ f x) ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
        (μ ^ 2 * ε) • metricMatrix w₀ e z ≤ metricMatrix (w₀ + T • χ) e z +
          leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ S ∈ Icc (T - δ) (T + δ),
        ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
          (μ ^ 2 * ε / 2) • metricMatrix w₀ e z ≤ metricMatrix (w₀ + S • χ) e z +
            leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z) := by
  intro μ
  have hμ : 0 < μ := lt_min one_pos hν
  have hμ' : μ ≤ 1 := min_le_left _ _
  obtain ⟨ρ, hρ⟩ := (nef_iff n X w₀ _ h₀).mp hnef (μ * ε) (mul_pos hμ hε)
  refine ⟨ρ,hρ,?_⟩
  intro f
  have hs (x : X) (hx : x ∈ U) : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ f x :=
    ((contMDiffAt_const (c := μ)).mul (hψ x hx)).add
      ((contMDiffAt_const (c := 1 - μ)).mul (ρ.contMDiff x))
  have hcentral (e : Chart n X) (z : Fin n → ℂ) (hz : z ∈ e.val.target)
      (hu : e.val.symm z ∈ U) : (μ ^ 2 * ε) • metricMatrix w₀ e z ≤
      metricMatrix (w₀ + T • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z) := by
    have hp : ContDiffAt ℝ 2 (ψ ∘ e.val.symm) z := by
      let : IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ X := real_smooth_manifold
      have he := IsManifold.subset_maximalAtlas
        (I := 𝓘(ℝ, Fin n → ℂ)) (n := ∞) e.property
      exact (contMDiffAt_iff_contDiffAt.mp ((hψ _ hu).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas he hz))).of_le (by simp)
    have hR := (metricMatrix_posDef hρ e hz).posSemidef.nonneg
    rw [metricMatrix_add, metricMatrix_smul, metricMatrix_add, metricMatrix_ddC ρ e hz] at hR
    have hlin : f ∘ e.val.symm = μ • (ψ ∘ e.val.symm) +
        (1 - μ) • (ρ ∘ e.val.symm) := rfl
    rw [hlin, levi_weighted hp ((smooth_in_chart ρ e hz).of_le (by simp))]
    apply weighted_matrix_lower hμ hμ' (hbar e z hz hu)
    rw [neg_smul, neg_le_iff_add_nonneg]
    exact hR
  exact ⟨hs, hcentral, barrier_hessian_stable h₀ (mul_pos (sq_pos_of_pos hμ) hε) hcentral⟩

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] in
/-- Removing the smooth summand changes the bound by a fixed amount.
The condition ψ ≤ 0 permits restoring the requested exponent ν. -/
theorem weighted_barrier_recover (hψ : ∀ x ∈ U, ψ x ≤ 0) (ρ : FunR) (C : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ U, ∀ a : ℝ,
      min 1 ν * ψ x + (1 - min 1 ν) * ρ x - C ≤ a → ν * ψ x - D ≤ a := by
  let μ := min 1 ν
  have hμ : μ ≤ 1 := min_le_left _ _
  have hν : μ ≤ ν := min_le_right _ _
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    ρ.contMDiff.continuous.continuousOn
  let D := C + (1 - μ) * M
  refine ⟨max D 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro x hx a ha
  have hp := mul_le_mul_of_nonpos_right hν (hψ x hx)
  have hr : |ρ x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x (mem_univ _)
  have hq := mul_le_mul_of_nonneg_left (abs_le.mp hr).1 (sub_nonneg.mpr hμ)
  change μ * ψ x + (1 - μ) * ρ x - C ≤ a at ha
  have hd : C + (1 - μ) * M ≤ max D 1 := le_max_left D 1
  linarith only [ha, hp, hq, hd]

end KAWA
