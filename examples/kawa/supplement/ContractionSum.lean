module

public import MixedCKNorm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Contracting squared tensor components

Each slot in the real orthonormal frame expansion contributes an
independent covariance sum when the absolute square is expanded.
-/

public section
noncomputable section
namespace KAWA.RealChart
open Complex
open scoped ComplexConjugate
set_option maxHeartbeats 850000

variable {m n r : ℕ}

theorem product_contraction (u : Fin m → Fin r → Fin n → ℂ) (f : (Fin m → Fin n) → ℂ) :
    ((∑ l : Fin m → Fin r, ‖∑ a : Fin m → Fin n, (∏ i, u i (l i) (a i)) * f a‖^2 : ℝ) : ℂ) =
      ∑ a : Fin m → Fin n, ∑ b : Fin m → Fin n,
        (∏ i, ∑ j, u i j (a i) * conj (u i j (b i))) * f a * conj (f b) := by
  let P := fun (l : Fin m → Fin r) (a : Fin m → Fin n) ↦ ∏ i, u i (l i) (a i)
  have hsq (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_sum]
  calc
    _ = ∑ l, ∑ a, ∑ b, (P l a * f a) * conj (P l b * f b) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hsq,map_sum,Finset.sum_mul]
      simp only [Finset.mul_sum,P]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Fintype.prod_sum,Finset.sum_mul,Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [P,map_mul,map_prod,Finset.prod_mul_distrib]
      ring

end KAWA.RealChart
