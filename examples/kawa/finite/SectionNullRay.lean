module

public import SectionSurfaceNull
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # A positive change of scale leaves the surface null locus unchanged -/

public section
noncomputable section
namespace KAWA
open Set Filter MeasureTheory IsManifold
open scoped ContDiff Manifold Topology ENNReal ComplexOrder
local notation "V" => (Fin 2 → ℂ)
local notation "J" => 𝓘(ℂ,V)
set_option maxHeartbeats 1400000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold J ω X]
    [T2Space X] [CompactSpace X]

omit [IsManifold J ω X] [T2Space X] [CompactSpace X] in
theorem RegularPiece.mass_smul_zero_iff (q : ↥(closedForms 2 X)) {r : ℝ} (hr : 0 < r)
    {A : Set X} (p : RegularPiece A) :
    p.mass (r • q) = 0 ↔ p.mass q = 0 := by
  cases p with
  | surface f D hD h =>
    have he (z : V) : surfaceDensity (r • q) f z = r ^ 2 * surfaceDensity q f z := by
      rw [surfaceDensity,metricMatrix_smul,Matrix.det_smul_of_tower,Fintype.card_fin,
        Complex.real_smul,Complex.re_ofReal_mul,surfaceDensity,mul_left_comm]
    simp only [RegularPiece.mass,he,ENNReal.ofReal_mul (sq_nonneg _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_eq_zero,
      or_iff_right (ENNReal.ofReal_pos.mpr (pow_pos hr 2)).ne']
  | curve e hE hA f D hD h =>
    have he (z : ℂ) : curveDensity (r • q) e f z = r * curveDensity q e f z := rfl
    simp only [RegularPiece.mass,he,ENNReal.ofReal_mul hr.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_eq_zero,
      or_iff_right (ENNReal.ofReal_pos.mpr hr).ne']

theorem surfaceNullLocus_smul (q : ↥(closedForms 2 X)) {r : ℝ} (hr : 0 < r) :
    surfaceNullLocus (r • q) = surfaceNullLocus q := by
  have he (A : Set X) : regularMass (r • q) A = 0 ↔ regularMass q A = 0 := by
    rw [regularMass_zero_iff,regularMass_zero_iff]
    exact forall_congr' fun p ↦ RegularPiece.mass_smul_zero_iff q hr p
  ext x
  simp only [surfaceNullLocus,mem_ofPred_eq,he]

namespace Ruled

theorem null_ambient_ray {r : ℝ} (hr : 0 < r) :
    surfaceNullLocus (r • ambientForm) = range exceptional := by
  rw [surfaceNullLocus_smul _ hr,← null_a.2.1,
    surfaceNullLocus_smul _ (inv_pos.mpr (mul_pos zero_lt_two Real.pi_pos))]

end Ruled
end KAWA
