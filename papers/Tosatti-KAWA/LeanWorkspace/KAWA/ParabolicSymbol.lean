module

public import LeanWorkspace.KAWA.MetricGradient
public import LeanWorkspace.KAWA.SmoothFamily
import LeanWorkspace.KAWA.FlowEvolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Ring

/-!
# The spatial principal symbol of KAWA (3.9)

The rank-one perturbation of a real Hessian by ξ ⊗ ξ contributes the
Hermitian square of the (1,0) part of ξ. The resulting symbol has a
uniform positive lower bound on every compact family of positive metrics.
The norm of the real covector here is the coordinate operator norm.
-/

public section

namespace KAWA

open Matrix Complex Set
open scoped ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "Cov" => ((Fin n → ℂ) →L[ℝ] ℝ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- Real rank-one Hessian increments in the conjugate-row convention. -/
theorem leviMatrix_covector_square (D : Cov) :
    leviMatrix (D.smulRight D) = vecMulVec (star (partialCoeffs D)) (partialCoeffs D) := by
  ext i j
  apply Complex.ext <;>
    simp only [leviMatrix, of_apply, leviValue, ContinuousLinearMap.smulRight_apply,
      _root_.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.star_apply, partialCoeffs, holomorphicPart,
      LinearMap.coe_mk, AddHom.coe_mk, Complex.star_def, mul_re, mul_im,
      conj_re, conj_im] <;> ring

/-- Strict positivity of the real principal symbol of the complex Laplacian. -/
theorem complexLaplacian_symbol_pos {A : Mat} (hA : A.PosDef) {D : Cov} (hD : D ≠ 0) :
    0 < (A⁻¹ * leviMatrix (D.smulRight D)).trace := by
  rw [leviMatrix_covector_square, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have hp := hA.inv.dotProduct_mulVec_pos (star_ne_zero.mpr
    (mt (partialCoeffs_eq_zero_iff D).mp hD))
  rwa [star_star] at hp

/-- The rank-one derivative of the coordinate expression for (3.6).
Here ρ is the reference volume density, independent of the Hessian. -/
theorem kahlerLog_symbol {A : Mat} (hA : A.PosDef) (D : Cov) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun t : ℝ ↦ Real.log
      ((n.factorial : ℝ) * (A + t • leviMatrix (D.smulRight D)).det.re / ρ))
      (A⁻¹ * leviMatrix (D.smulRight D)).trace.re 0 := by
  let B := leviMatrix (D.smulRight D)
  have hd : HasDerivAt (fun r : ℝ ↦ A + r • B) B 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const B).const_add A
  have hi : IsUnit (A + (0 : ℝ) • B).det := by
    rw [zero_smul, add_zero]
    exact isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have he := (hasDerivWithinAt_det (hd.hasDerivWithinAt (s := univ)) hi).hasDerivAt Filter.univ_mem
  rw [zero_smul, add_zero] at he
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) he
  change HasDerivAt (fun r : ℝ ↦ (A + r • B).det.re) (A.det * (A⁻¹ * B).trace).re 0 at hr
  have hdet := Complex.pos_iff.mp hA.det_pos
  rw [Complex.mul_re, ← hdet.2, zero_mul, sub_zero] at hr
  have hf := factorial_pos_real n
  have h := ((hr.const_mul (n.factorial : ℝ)).div_const ρ).log
    (show (n.factorial : ℝ) * (A + (0 : ℝ) • B).det.re / ρ ≠ 0 from by
      rw [zero_smul, add_zero]
      exact (div_pos (mul_pos hf hdet.1) hρ).ne')
  rw [zero_smul, add_zero, div_div_div_cancel_right₀ hρ.ne',
    mul_div_mul_left _ _ hf.ne', mul_div_cancel_left₀ _ hdet.1.ne'] at h
  exact h

private theorem continuous_partialCoeffs :
    Continuous (partialCoeffs (n := n)) := by
  apply continuous_pi
  intro i
  let v : Fin n → ℂ := Pi.single i 1
  have h (u : Fin n → ℂ) : Continuous (fun D : Cov ↦ D u) :=
    continuous_id.clm_apply continuous_const
  have he : (fun D : Cov ↦ partialCoeffs D i) =
      (fun D : Cov ↦ ((D v / 2 : ℝ) : ℂ) + ((-D (I • v) / 2 : ℝ) : ℂ) * I) :=
    funext fun D ↦ (Complex.re_add_im (partialCoeffs D i)).symm
  rw [he]
  exact (continuous_ofReal.comp ((h v).div_const 2)).add
    ((continuous_ofReal.comp ((h (I • v)).neg.div_const 2)).mul continuous_const)

private theorem leviMatrix_covector_smul (D : Cov) (r : ℝ) :
    leviMatrix ((r • D).smulRight (r • D)) = r ^ 2 • leviMatrix (D.smulRight D) := by
  have h : partialCoeffs (r • D) = r • partialCoeffs D := by
    funext i
    apply Complex.ext <;> simp only [partialCoeffs, holomorphicPart, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.smul_apply, _root_.smul_apply, Complex.smul_re, Complex.smul_im,
      smul_eq_mul] <;> ring
  rw [leviMatrix_covector_square, leviMatrix_covector_square, h, star_smul, star_trivial,
    smul_vecMulVec, vecMulVec_smul, smul_smul, sq]

/-- The ellipticity constant is chosen before both the coefficient matrix
and the real covector. This also covers empty families and dimension zero. -/
theorem complexLaplacian_symbol_lower_bound {K : Set Mat} (hK : IsCompact K)
    (hp : ∀ A ∈ K, A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ A ∈ K, ∀ D : Cov,
      c * ‖D‖ ^ 2 ≤ (A⁻¹ * leviMatrix (D.smulRight D)).trace.re := by
  have hi : ContinuousOn Inv.inv K := by
    intro A hA
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hp A hA).det_pos.ne'
  let F : Mat × Cov → ℝ := fun p ↦ (p.1 * leviMatrix (p.2.smulRight p.2)).trace.re
  have hc : Continuous F := by
    have h := continuous_partialCoeffs (n := n) |>.comp
      (continuous_snd (X := Mat) (Y := Cov))
    simp only [F, leviMatrix_covector_square]
    exact continuous_re.comp (continuous_fst.matrix_mul (h.star.matrix_vecMulVec h)).matrix_trace
  have hs := (hK.image_of_continuousOn hi).prod (isCompact_sphere (0 : Cov) 1)
  obtain ⟨c, hc₀, hc'⟩ := hs.exists_forall_le' hc.continuousOn (a := 0) (by
    rintro ⟨B,D⟩ ⟨⟨A,hA,rfl⟩,hD⟩
    have hne : D ≠ 0 := norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp hD).trans_ne one_ne_zero)
    exact (Complex.pos_iff.mp (complexLaplacian_symbol_pos (hp A hA) hne)).1)
  refine ⟨c, hc₀, ?_⟩
  intro A hA D
  by_cases hD : D = 0
  · rw [leviMatrix_covector_square, (partialCoeffs_eq_zero_iff D).mpr hD]
    simp [hD]
  let d := ‖D‖⁻¹ • D
  have hd : d ∈ Metric.sphere (0 : Cov) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hD)
  have hbound := hc' (A⁻¹, d) ⟨⟨A,hA,rfl⟩,hd⟩
  have he := leviMatrix_covector_smul d ‖D‖
  have hd' : ‖D‖ • d = D := smul_inv_smul₀ (norm_ne_zero_iff.mpr hD) D
  rw [hd'] at he
  rw [he, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, mul_comm c]
  exact mul_le_mul_of_nonneg_left hbound (sq_nonneg _)

open scoped Manifold ContDiff

/-- Uniform ellipticity in a chart on any compact subset of the space-time
domain, including the initial time. The same bound works for every reference
volume. No evolution equation is assumed for the positive family. -/
theorem SmoothMetricFamily.kahlerLog_symbol_lower_bound
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w : ℝ → ↥(closedForms n X)} {T : ℝ} (hw : SmoothMetricFamily w T)
    (hp : ∀ t ∈ Ico 0 T, IsKahler (w t)) (e : Chart n X)
    {S : Set (ℝ × (Fin n → ℂ))} (hS : IsCompact S) (hs : S ⊆ Ico 0 T ×ˢ e.val.target) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ S, ∀ D : Cov, ∀ Ω : PositiveVolume n X,
      let A := metricMatrix (w p.1) e p.2
      c * ‖D‖ ^ 2 ≤ deriv (fun r : ℝ ↦ Real.log
        ((n.factorial : ℝ) * (A + r • leviMatrix (D.smulRight D)).det.re /
          Ω.density e p.2)) 0 := by
  let G : ℝ × (Fin n → ℂ) → Mat := fun p ↦ metricMatrix (w p.1) e p.2
  have hK : IsCompact (G '' S) := hS.image_of_continuousOn ((hw e).continuousOn.mono hs)
  have hpos (p) (h : p ∈ S) : (G p).PosDef := metricMatrix_posDef (hp p.1 (hs h).1) e (hs h).2
  obtain ⟨c,hc,hl⟩ := complexLaplacian_symbol_lower_bound hK (by
    rintro _ ⟨p,h,rfl⟩
    exact hpos p h)
  refine ⟨c,hc,fun p h D Ω ↦ ?_⟩
  dsimp only
  rw [(kahlerLog_symbol (hpos p h) D (Ω.positive e p.2 (hs h).2)).deriv]
  exact hl _ (mem_image_of_mem G h) D

end KAWA
