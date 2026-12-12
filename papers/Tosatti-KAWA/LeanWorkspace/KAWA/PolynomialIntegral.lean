module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Integrating bounded-degree families of polynomials

Fixed interpolation nodes allow us to exchange integration and differentiation
without differentiating the choice of coefficients in the space variable.
-/

public section
namespace KAWA
open MeasureTheory Polynomial Filter
open scoped Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
  {F : ℝ → α → ℝ}

/-- An integral of polynomials of uniformly bounded degree is a polynomial.
The values and derivatives come from the very same interpolant. -/
theorem integral_polynomial_family
    (h : ∀ x, ∃ p : Polynomial ℝ, p.degree < ↑(n+1) ∧ ∀ t, p.eval t = F t x)
    (hi : ∀ t, Integrable (F t) μ) :
    ∃ p : Polynomial ℝ, p.degree < ↑(n+1) ∧ (∀ t, p.eval t = ∫ x, F t x ∂μ) ∧
      ∀ (t : ℝ) (g : α → ℝ), (∀ x, HasDerivAt (fun s ↦ F s x) (g x) t) →
        p.derivative.eval t = ∫ x, g x ∂μ := by
  let S := Finset.range (n+1)
  let v : ℕ → ℝ := fun i ↦ i
  have hv : Set.InjOn v ↑S := Nat.cast_injective.injOn
  have hS : S.card = n+1 := Finset.card_range _
  let B := Lagrange.basis S v
  let R := fun i ↦ ∫ x, F (v i) x ∂μ
  let p := Lagrange.interpolate S v R
  have hdeg : p.degree < ↑(n+1) := by
    simpa only [hS] using Lagrange.degree_interpolate_lt R hv
  have hp (t : ℝ) : p.eval t = ∑ i ∈ S, R i * (B i).eval t := by
    simp only [p, Lagrange.interpolate_apply, eval_finsetSum, eval_C_mul, B]
  have hf (t : ℝ) (x : α) : F t x = ∑ i ∈ S, F (v i) x * (B i).eval t := by
    obtain ⟨q, hq, he⟩ := h x
    have H := congrArg (eval t) (Lagrange.eq_interpolate hv (f := q) (by rwa [hS]))
    simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_C_mul, he, B] using H
  have hint (u : ℕ → ℝ) :
      ∑ i ∈ S, R i * u i = ∫ x, ∑ i ∈ S, F (v i) x * u i ∂μ := by
    rw [integral_finsetSum S (f := fun i x ↦ F (v i) x * u i)
      (fun i _ ↦ (hi (v i)).mul_const _)]
    simp only [integral_mul_const, R]
  refine ⟨p, hdeg, fun t ↦ ?_, fun t g hg ↦ ?_⟩
  · rw [hp, hint (fun i ↦ (B i).eval t)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (hf t x).symm)
  · have hd (r : ℕ → ℝ) :
        HasDerivAt (fun s ↦ ∑ i ∈ S, r i * (B i).eval s)
          (∑ i ∈ S, r i * (B i).derivative.eval t) t :=
      HasDerivAt.fun_sum fun i _ ↦ ((B i).hasDerivAt t).const_mul _
    have hd' := (hd R).congr_of_eventuallyEq (Eventually.of_forall hp)
    rw [(p.hasDerivAt t).unique hd', hint (fun i ↦ (B i).derivative.eval t)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦
      ((hd (fun i ↦ F (v i) x)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ hf s x)).unique (hg x))

/-- A polynomial on a line with derivative zero near the origin is constant
everywhere, including where the geometric interpretation degenerates. -/
theorem polynomial_constant_of_local_derivative {p : Polynomial ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), p.derivative.eval t = 0) (s : ℝ) :
    p.eval s = p.eval 0 := by
  have hd : p.derivative = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    exact infinite_of_mem_nhds (0 : ℝ) (show ∀ᶠ t in 𝓝 (0 : ℝ),
      p.derivative.eval t = (0 : Polynomial ℝ).eval t by simpa using h)
  rw [Polynomial.eq_C_of_derivative_eq_zero hd, eval_C, eval_C]

end KAWA
