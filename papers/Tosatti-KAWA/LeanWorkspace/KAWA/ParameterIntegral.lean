module

public import LeanWorkspace.KAWA.LeviTransform
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Parameter differentiation of the time integral in KAWA §3.2

All spatial derivatives are taken on an open coordinate domain U. They
are assumed jointly continuous up to both time endpoints. No derivative
in time or extension across the boundary of U is needed.
-/

public section

namespace KAWA

open Set Filter MeasureTheory
open scoped ContDiff Topology

section Derivatives

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (f : ℝ → E → F) {a b : ℝ} {U : Set E}
  (hU : IsOpen U) (hf : ∀ t ∈ uIcc a b, ContDiffOn ℝ ∞ (f t) U)
  (hc : ∀ k : ℕ, ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (f p.1) p.2)
    (uIcc a b ×ˢ U))

include hU hf hc

omit [CompleteSpace F] in
/-- Differentiate the time integral of the k-th spatial derivative.
Currying identifies its spatial derivative with the (k+1)-st one. -/
theorem hasFDerivAt_integral_iteratedFDeriv (k : ℕ) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y ↦ ∫ t in a..b, iteratedFDeriv ℝ k (f t) y)
      (∫ t in a..b, fderiv ℝ (iteratedFDeriv ℝ k (f t)) x) x := by
  have hswap : MapsTo Prod.swap (U ×ˢ uIcc a b) (uIcc a b ×ˢ U) :=
    fun _ hp ↦ ⟨hp.2, hp.1⟩
  apply intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (f := fun y t ↦ iteratedFDeriv ℝ k (f t) y) (hU.mem_nhds hx)
  · exact (hc k).comp continuous_swap.continuousOn hswap
  · intro t ht y hy
    have hd := ((hf t ht).contDiffAt (hU.mem_nhds hy)).of_le (m := (↑(k + 1 : ℕ))) (by simp)
    exact (hd.differentiableAt_iteratedFDeriv (Nat.cast_lt.2 k.lt_succ_self)).differentiableWithinAt
  · simp only [fderiv_iteratedFDeriv]
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F
    exact L.continuous.comp_continuousOn ((hc (k + 1)).comp continuous_swap.continuousOn hswap)

/-- Every spatial derivative, as a continuous multilinear map, commutes
with integration over an arbitrary oriented finite time interval. -/
theorem iteratedFDeriv_parameterIntegral (k : ℕ) {x : E} (hx : x ∈ U) :
    iteratedFDeriv ℝ k (fun y ↦ ∫ t in a..b, f t y) x =
      ∫ t in a..b, iteratedFDeriv ℝ k (f t) x := by
  induction k generalizing x with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearIsometry
    exact (L.intervalIntegral_comp_comm (a := a) (b := b) (μ := volume) (fun t ↦ f t x)).symm
  | succ k ih =>
    have he : iteratedFDeriv ℝ k (fun y ↦ ∫ t in a..b, f t y) =ᶠ[𝓝 x]
        (fun y ↦ ∫ t in a..b, iteratedFDeriv ℝ k (f t) y) :=
      (hU.eventually_mem hx).mono fun _ hy ↦ ih hy
    have hd := (hasFDerivAt_integral_iteratedFDeriv f hU hf hc k hx).congr_of_eventuallyEq he
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hd.fderiv]
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F
    exact (LinearIsometry.intervalIntegral_comp_comm (𝕜 := ℝ) (E := E →L[ℝ] E [×k]→L[ℝ] F)
        (F := E [×(k + 1)]→L[ℝ] F) L.symm.toLinearIsometry (a := a) (b := b) (μ := volume)
        (fun t ↦ fderiv ℝ (iteratedFDeriv ℝ k (f t)) x)).symm

/-- Smoothness of the integrated potential on its open parameter domain. -/
theorem contDiffOn_parameterIntegral :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ t in a..b, f t x) U := by
  have hd (k : ℕ) : DifferentiableOn ℝ
      (iteratedFDerivWithin ℝ k (fun x ↦ ∫ t in a..b, f t x) U) U := by
    have h : DifferentiableOn ℝ (fun x ↦ ∫ t in a..b, iteratedFDeriv ℝ k (f t) x) U :=
      fun _ hx ↦ DifferentiableAt.differentiableWithinAt
        (hasFDerivAt_integral_iteratedFDeriv f hU hf hc k hx).differentiableAt
    exact h.congr fun x hx ↦ ((iteratedFDerivWithin_of_isOpen k hU) hx).trans
      (iteratedFDeriv_parameterIntegral f hU hf hc k hx)
  exact (contDiffOn_iff_continuousOn_differentiableOn hU.uniqueDiffOn).mpr
    ⟨fun k _ ↦ (hd k).continuousOn, fun k _ ↦ hd k⟩

/-- The Fréchet derivative in uncurried degree-one notation. -/
theorem fderiv_parameterIntegral {x : E} (hx : x ∈ U) :
    fderiv ℝ (fun y ↦ ∫ t in a..b, f t y) x = ∫ t in a..b, fderiv ℝ (f t) x := by
  let L := continuousMultilinearCurryFin1 ℝ E F
  have he (g : E → F) : L (iteratedFDeriv ℝ 1 g x) = fderiv ℝ g x := by
    apply L.symm.injective
    rw [L.symm_apply_apply]
    apply ContinuousMultilinearMap.ext
    intro v
    exact iteratedFDeriv_one_apply v
  rw [← he, iteratedFDeriv_parameterIntegral f hU hf hc 1 hx]
  refine (L.toLinearIsometry.intervalIntegral_comp_comm (a := a) (b := b)
    (μ := volume) (fun t ↦ iteratedFDeriv ℝ 1 (f t) x)).symm.trans ?_
  exact congrArg (fun g : ℝ → (E →L[ℝ] F) ↦ ∫ t in a..b, g t) (funext fun t ↦ he (f t))

/-- A linear operation on the k-th spatial derivative can be moved
through the integral. It need only agree with the operation on smooth germs. -/
theorem linear_derivative_parameterIntegral {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (k : ℕ)
    (L : (E [×k]→L[ℝ] F) →L[ℝ] G) (D : (E → F) → E → G)
    (he : ∀ (g : E → F) y, ContDiffAt ℝ ∞ g y → D g y = L (iteratedFDeriv ℝ k g y))
    {x : E} (hx : x ∈ U) :
    D (fun y ↦ ∫ t in a..b, f t y) x = ∫ t in a..b, D (f t) x := by
  have h := (contDiffOn_parameterIntegral f hU hf hc).contDiffAt (hU.mem_nhds hx)
  have hi : ContinuousOn (fun t ↦ iteratedFDeriv ℝ k (f t) x) (uIcc a b) :=
    (hc k).comp (continuous_id.prodMk (continuous_const (y := x))).continuousOn
      fun _ ht ↦ ⟨ht, hx⟩
  rw [he _ _ h, iteratedFDeriv_parameterIntegral f hU hf hc k hx]
  refine (L.intervalIntegral_comp_comm (μ := volume) hi.intervalIntegrable).symm.trans ?_
  exact intervalIntegral.integral_congr fun t ht ↦
    (he (f t) x ((hf t ht).contDiffAt (hU.mem_nhds hx))).symm

end Derivatives

section ComplexHessian

local notation "V(" m ")" => (Fin m → ℂ)

/-- Continuous real linear transformation from second derivatives to
alternating forms, with the normalization of `dC`. -/
@[expose] noncomputable def ddCOfHessian (n : ℕ) :
    (V(n) [×2]→L[ℝ] ℝ) →L[ℝ] (V(n) [⋀^Fin 2]→L[ℝ] ℝ) :=
  let R := continuousMultilinearCurryRightEquiv' ℝ 1 V(n) ℝ
  let L := continuousMultilinearCurryFin1 ℝ V(n) (V(n) →L[ℝ] ℝ)
  let C := ContinuousLinearMap.compL ℝ V(n) (V(n) →L[ℝ] ℝ)
    (V(n) [⋀^Fin 1]→L[ℝ] ℝ) (dC (Fin n))
  let A := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V(n) ℝ (n := 1)
  A.comp (C.comp (L.toContinuousLinearEquiv.toContinuousLinearMap.comp
    R.toContinuousLinearEquiv.toContinuousLinearMap))

/-- The linear transformation above produces the actual exterior derivative
of the one-form `dᶜg` at a point of C² regularity. -/
theorem extDeriv_dC_eq_ddCOfHessian {n : ℕ} {g : V(n) → ℝ} {x : V(n)}
    (hg : ContDiffAt ℝ 2 g x) :
    extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ g y)) x =
      ddCOfHessian n (iteratedFDeriv ℝ 2 g x) := by
  let R := continuousMultilinearCurryRightEquiv' ℝ 1 V(n) ℝ
  let L := continuousMultilinearCurryFin1 ℝ V(n) (V(n) →L[ℝ] ℝ)
  have hR : R (iteratedFDeriv ℝ 2 g x) = iteratedFDeriv ℝ 1 (fderiv ℝ g) x := by
    rw [iteratedFDeriv_succ_eq_comp_right (n := 1), Function.comp_apply]
    exact R.apply_symm_apply _
  have hL : L (iteratedFDeriv ℝ 1 (fderiv ℝ g) x) = fderiv ℝ (fderiv ℝ g) x := by
    apply L.symm.injective
    rw [L.symm_apply_apply]
    apply ContinuousMultilinearMap.ext
    intro v
    exact iteratedFDeriv_one_apply v
  have hd := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  rw [extDeriv, ← Function.comp_def (dC (Fin n)), ((dC (Fin n)).hasFDerivAt.comp x hd).fderiv,
    ← hL, ← hR]
  rfl

/-- Integrating a smooth potential in time commutes with taking its real
(1,1) Hessian in the spatial variables, as an equality of two-forms. -/
theorem extDeriv_dC_parameterIntegral {n : ℕ} (f : ℝ → V(n) → ℝ) {a b : ℝ} {U : Set V(n)}
    (hU : IsOpen U) (hf : ∀ t ∈ uIcc a b, ContDiffOn ℝ ∞ (f t) U)
    (hc : ∀ k : ℕ, ContinuousOn (fun p : ℝ × V(n) ↦ iteratedFDeriv ℝ k (f p.1) p.2)
      (uIcc a b ×ˢ U))
    {x : V(n)} (hx : x ∈ U) :
    extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ (fun z ↦ ∫ t in a..b, f t z) y)) x =
      ∫ t in a..b, extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ (f t) y)) x := by
  exact linear_derivative_parameterIntegral f hU hf hc
    (G := V(n) [⋀^Fin 2]→L[ℝ] ℝ) 2 (ddCOfHessian n)
    (fun g p ↦ extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ g y)) p)
    (fun _ _ hg ↦ extDeriv_dC_eq_ddCOfHessian (hg.of_le (by simp))) hx

end ComplexHessian

end KAWA
