module

public import QValuedFunctionsRevisited.Sobolev
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Uniqueness of scalar derivatives used in the intrinsic Sobolev definition -/

public section
namespace BoundaryMinimizers
open MeasureTheory Set Filter
open scoped ContDiff

/-- On an open domain, two integrable representatives of the same weak partial
derivative coincide almost everywhere. -/
theorem IsWeakPartial.ae_eq {m : ℕ} {Ω : Set (Source m)} (hΩ : IsOpen Ω)
    {f g h : Source m → ℝ} {j : Fin m} (hg : IsWeakPartial Ω f g j)
    (hh : IsWeakPartial Ω f h j) (hgi : IntegrableOn g Ω) (hhi : IntegrableOn h Ω) :
    g =ᵐ[volume.restrict Ω] h := by
  have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (f := g - h) (hgi.sub hhi).locallyIntegrableOn
  have htest : ∀ φ : Source m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, φ x • (g - h) x = 0 := by
    intro φ hφ hs hsub
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx => by
      have hn : x ∉ tsupport φ := fun hm => hx (hsub hm)
      simp [image_eq_zero_of_notMem_tsupport hn])]
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub, sub_eq_zero]
    · simpa only [smul_eq_mul, mul_comm] using (hg φ hφ hs hsub).trans (hh φ hφ hs hsub).symm
    · exact (show Integrable g (volume.restrict Ω) from hgi).locallyIntegrable
        |>.integrable_smul_left_of_hasCompactSupport hφ.continuous hs
    · exact (show Integrable h (volume.restrict Ω) from hhi).locallyIntegrable
        |>.integrable_smul_left_of_hasCompactSupport hφ.continuous hs
  apply (ae_restrict_iff' hΩ.measurableSet).mpr
  filter_upwards [hz htest] with x hx hxΩ using sub_eq_zero.mp (hx hxΩ)

end BoundaryMinimizers
