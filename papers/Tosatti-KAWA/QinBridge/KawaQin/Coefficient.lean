module

public import LeanWorkspace.KAWA.PolynomialIntegral
import Mathlib.LinearAlgebra.Lagrange

/-! # Recovering all mixed integrals from a single volume polynomial -/

public section
namespace KAWA
open Polynomial MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}

/-- Extract a coefficient without a parametric differentiation theorem. The
same interpolation nodes work on every fiber, so only finitely many integrals
of the original function enter the calculation. -/
theorem integral_coeff_eq_zero_of_constant {p : α → Polynomial ℝ}
    (hdeg : ∀ x, (p x).degree < ↑(n+1))
    (hi : ∀ t, Integrable (fun x ↦ (p x).eval t) μ)
    {c : ℝ} (hc : ∀ t, (∫ x, (p x).eval t ∂μ) = c)
    {k : ℕ} (hk : k ≠ 0) :
    (∫ x, (p x).coeff k ∂μ) = 0 := by
  let S := Finset.range (n+1)
  let v : ℕ → ℝ := fun i ↦ i
  have hv : Set.InjOn v ↑S := Nat.cast_injective.injOn
  have hS : S.card = n+1 := Finset.card_range _
  let b := fun i ↦ (Lagrange.basis S v i).coeff k
  have he (q : Polynomial ℝ) (hq : q.degree < ↑(n+1)) :
      q.coeff k = ∑ i ∈ S, q.eval (v i) * b i := by
    have hh := congrArg (fun r : Polynomial ℝ ↦ r.coeff k)
      (Lagrange.eq_interpolate hv (f := q) (by rwa [hS]))
    simpa only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, b] using hh
  have hC : (C c).degree < ↑(n+1) := by
    apply lt_of_le_of_lt degree_C_le
    exact_mod_cast Nat.succ_pos n
  have hconst := he _ hC
  simp only [coeff_C_of_ne_zero hk, eval_C] at hconst
  simp_rw [fun x ↦ he (p x) (hdeg x)]
  rw [integral_finsetSum S (f := fun i x ↦ (p x).eval (v i) * b i)
    (fun i _ ↦ (hi (v i)).mul_const _)]
  simpa only [integral_mul_const, hc] using hconst.symm

end KAWA
