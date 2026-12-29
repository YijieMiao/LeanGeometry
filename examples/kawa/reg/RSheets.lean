module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Signed integration over a countable family of finite sheets

Group the countable sum of the sheet integrals into finite fibers of a
fixed positive degree. Neither the integrand nor the integrals are required
to be nonnegative.
-/

public section
namespace KAWA.CT

open MeasureTheory Set

/-- Each base piece has exactly `d` disjoint sheets with equal integral.
If all sheets cover almost everywhere, the base integrals sum to one
`d`-th of the total signed integral. -/
theorem hasSum_of_sheets {ι Y : Type*} [Countable ι] [MeasurableSpace Y]
    {μ : Measure Y} {F : Y → ℝ} (hf : Integrable F μ) {d : ℕ} (hd : 0 < d)
    (U : ι → Fin d → Set Y) (hm : ∀ i k, MeasurableSet (U i k))
    (hp : Pairwise (Function.onFun Disjoint (fun p : ι × Fin d ↦ U p.1 p.2)))
    (ha : ∀ᵐ y ∂μ, ∃ i k, y ∈ U i k) {v : ι → ℝ}
    (hv : ∀ i k, ∫ y in U i k, F y ∂μ = v i) :
    HasSum v ((∫ y, F y ∂μ) / (d : ℝ)) := by
  let S (p : ι × Fin d) := U p.1 p.2
  have hcover : ∀ᵐ y ∂μ, y ∈ ⋃ p, S p := by
    filter_upwards [ha] with y hy
    obtain ⟨i, k, hy⟩ := hy
    exact mem_iUnion.mpr ⟨(i, k), hy⟩
  have ht := hasSum_integral_iUnion (s := S) (fun p ↦ hm p.1 p.2) hp hf.integrableOn
  rw [Measure.restrict_eq_self_of_ae_mem hcover] at ht
  have hgroup : HasSum (fun i ↦ (d : ℝ) * v i) (∫ y, F y ∂μ) := by
    apply ht.prod_fiberwise
    intro i
    change HasSum (fun k ↦ ∫ y in U i k, F y ∂μ) ((d : ℝ) * v i)
    simp_rw [hv]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using hasSum_fintype (fun _ : Fin d ↦ v i)
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simpa only [mul_div_cancel_left₀ _ hd'] using hgroup.div_const (d : ℝ)

end KAWA.CT
