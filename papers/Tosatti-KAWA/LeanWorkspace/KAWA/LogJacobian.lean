module

public import LeanWorkspace.KAWA.LeviTransform
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The holomorphic Jacobian term in the Ricci transformation law

At a nonzero point, divide the holomorphic function by its value there
before taking the complex logarithm. Its normalized value is one, so the
principal logarithm is holomorphic on a neighbourhood. This avoids any
global logarithm assumption and works even on the negative real axis.
-/

public section

namespace KAWA

open Complex Filter
open scoped Topology ContDiff

variable {n : ℕ} {g : (Fin n → ℂ) → ℂ} {a : Fin n → ℂ}

/-- Local representation of log |g|² as the real part of a holomorphic function. -/
theorem log_normSq_eventually_re (hg : ContDiffAt ℂ ω g a) (ha : g a ≠ 0) :
    ∃ F : (Fin n → ℂ) → ℂ, ContDiffAt ℂ ω F a ∧
      (fun z ↦ Real.log (Complex.normSq (g z))) =ᶠ[𝓝 a] fun z ↦ (F z).re := by
  let F := fun z ↦ (2 : ℂ) * log (g z / g a) + (Real.log (normSq (g a)) : ℂ)
  have hs : g a / g a ∈ slitPlane := by rw [div_self ha]; exact one_mem_slitPlane
  have hd : ContDiffAt ℂ ω (fun z ↦ log (g z / g a)) a :=
    ContDiffAt.comp (g := Complex.log) (f := fun z ↦ g z / g a) a
      (Complex.contDiffAt_log hs (n := ω)) (hg.div_const (g a))
  refine ⟨F, (contDiffAt_const.mul hd).add contDiffAt_const, ?_⟩
  filter_upwards [hg.continuousAt.eventually_ne ha] with z hz
  simp only [F, add_re, ofReal_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
    log_re, Complex.norm_div, Real.log_div (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr ha),
    normSq_eq_norm_sq, Real.log_pow, Nat.cast_ofNat]
  ring

/-- Smooth real regularity of log |g|² at every point where g is nonzero. -/
theorem contDiffAt_log_normSq (hg : ContDiffAt ℂ ω g a) (ha : g a ≠ 0) :
    ContDiffAt ℝ ∞ (fun z ↦ Real.log (Complex.normSq (g z))) a := by
  obtain ⟨F, hF, he⟩ := log_normSq_eventually_re hg ha
  exact (reCLM.contDiff.contDiffAt.comp a
    ((hF.restrict_scalars ℝ).of_le (m := ∞) (by simp))).congr_of_eventuallyEq he

/-- The real part of a holomorphic function has vanishing real (1,1) Hessian. -/
theorem extDeriv_dC_re_zero (hg : ContDiffAt ℂ 2 g a) :
    extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ (fun z ↦ (g z).re) y)) a = 0 := by
  let F : (Fin n → ℂ) → (Fin 1 → ℂ) := fun z _ ↦ g z
  let L : (Fin 1 → ℂ) →L[ℝ] ℝ := reCLM.comp (ContinuousLinearMap.proj 0)
  have hF : ContDiffAt ℂ 2 F a := contDiffAt_pi.mpr fun _ ↦ hg
  have hL : ContDiffAt ℝ 2 L (F a) := L.contDiff.contDiffAt
  apply ContinuousAlternatingMap.ext
  intro p
  have hp : p = ![p 0, p 1] := by
    funext i
    fin_cases i <;> rfl
  change extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ (L ∘ F) y)) a p = 0
  rw [hp, extDeriv_dC_comp_complex hL hF, extDeriv_dC_eq hL]
  have hd : fderiv ℝ L = Function.const _ L := funext fun _ ↦ L.fderiv
  rw [hd, fderiv_const]
  simp [leviValue]

/-- The Jacobian factor |g|² in the transformation of a volume density
contributes zero to the Ricci form wherever g is holomorphic and nonzero. -/
theorem extDeriv_dC_log_normSq_zero (hg : ContDiffAt ℂ ω g a) (ha : g a ≠ 0) :
    extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ (fun z ↦ Real.log (Complex.normSq (g z))) y)) a = 0 := by
  obtain ⟨F, hF, he⟩ := log_normSq_eventually_re hg ha
  rw [← Function.comp_def (dC (Fin n)), ((he.fderiv (𝕜 := ℝ)).fun_comp (dC (Fin n))).extDeriv_eq]
  exact extDeriv_dC_re_zero (hF.of_le (by simp))

end KAWA
