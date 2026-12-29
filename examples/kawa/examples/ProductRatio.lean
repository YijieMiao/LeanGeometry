module

public import ProductTrace
import Mathlib.Tactic.FieldSimp

/-! # Ratios of diagonal coefficients for a constant-trace representative -/

public section
noncomputable section
namespace KAWA.SphereProduct
open Set Filter
open scoped ContDiff Manifold Topology
local notation "P" => OnePoint ℂ
local notation "S" => (OnePoint ℂ × OnePoint ℂ)
local notation "V" => (Fin 2 → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), S; 𝓘(ℝ, ℝ), ℝ⟯
local notation "d(" z "," i ")" => (1 + ‖z i‖ ^ 2)⁻¹ ^ 2
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


theorem diag_ratios (a : ↥(closedForms 2 S)) (c : ℝ)
    (hc : ∀ x, metricTrace prod_kahler a x = c) (e : Chart 2 S) (z : V) :
    metricMatrix a e z 0 0 = Complex.ofReal (d(z,0) * firstRatio a (e.val.symm z)) ∧
    metricMatrix a e z 1 1 = Complex.ofReal (d(z,1) * (c - firstRatio a (e.val.symm z))) := by
  have hz : z ∈ e.val.target := (target_eq e).symm ▸ mem_univ z
  have h := metricTrace_apply prod_kahler a e hz
  rw [hc,prod_trace,← firstRatio_eq] at h
  have hn (i : Fin 2) : Complex.ofReal (d(z,i)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  constructor
  · rw [Complex.ofReal_mul,firstRatio_eq,mul_div_cancel₀ _ (hn 0)]
  rw [Complex.ofReal_mul,Complex.ofReal_sub,h,add_sub_cancel_left,mul_div_cancel₀ _ (hn 1)]

theorem levi_along (i : Fin 2) (z : V) {g f : V → ℝ} (r s : ℝ)
    (hg : ContDiffAt ℝ 2 g z) (hf : ContDiffAt ℝ 2 f z)
    (he : ∀ t : ℂ, g (z + t • Pi.single i 1) = r * f (z + t • Pi.single i 1) + s) :
    leviMatrix (fderiv ℝ (fderiv ℝ g) z) i i =
      (r : ℂ) * leviMatrix (fderiv ℝ (fderiv ℝ f) z) i i := by
  let v : V := Pi.single i 1
  have H (u w : ℂ) :
      fderiv ℝ (fderiv ℝ g) z (u • v) (w • v) =
        r * fderiv ℝ (fderiv ℝ f) z (u • v) (w • v) := by
    have h₁ := second_deriv_affine_line (g := g) z v (z := 0) (by simpa using hg) u w
    have h₂ := second_deriv_affine_line (g := f) z v (z := 0) (by simpa using hf) u w
    simp only [zero_smul,add_zero] at h₁ h₂
    rw [← h₁,← h₂]
    have hline : (fun t : ℂ ↦ g (z + t • v)) =
        fun t : ℂ ↦ (r • (fun t : ℂ ↦ f (z + t • v))) t + s := funext he
    have hd : fderiv ℝ (fun t : ℂ ↦ g (z + t • v)) =
        r • fderiv ℝ (fun t : ℂ ↦ f (z + t • v)) := by
      rw [hline]
      funext t
      rw [fderiv_add_const,fderiv_const_smul_field]
    rw [hd,fderiv_const_smul_field]
    rfl
  have h₁ := H 1 1
  have h₂ := H Complex.I Complex.I
  have h₃ := H Complex.I 1
  have h₄ := H 1 Complex.I
  simp only [one_smul] at h₁ h₃ h₄
  change leviValue _ v v = (r : ℂ) * leviValue _ v v
  apply Complex.ext <;> simp only [leviValue,h₁,h₂,h₃,h₄,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im] <;> ring

end KAWA.SphereProduct
