module

public import LeanGeometry.Geometry.Kahler.VolumeRigidity
public import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic.FieldSimp

/-! # Radial integral and real volume normalization for KAWA Example 3.12 -/

public section
noncomputable section
namespace KAWA
open MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Topology ENNReal Manifold ContDiff RealInnerProductSpace
local notation "E" => EuclideanSpace ℂ (Fin 1)
local notation "V" => (Fin 1 → ℂ)
set_option maxHeartbeats 1000000


private theorem radial_one :
    (∫ r : ℝ in Ioi 0, r * (1 + r ^ 2)⁻¹ ^ 2) = 1 / 2 := by
  let g : ℝ → ℝ := fun r ↦ -(1 + r ^ 2)⁻¹ / 2
  have hd (r : ℝ) (_ : r ∈ Ici 0) :
      HasDerivAt g (r * (1 + r ^ 2)⁻¹ ^ 2) r := by
    have h := ((hasDerivAt_id' r).pow 2).const_add 1
    have h' := ((h.inv (by dsimp; positivity)).neg).div_const 2
    convert h' using 1
    dsimp
    field_simp
  have ht : Tendsto g atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℝ ↦ 1 + r ^ 2) atTop atTop :=
      tendsto_atTop_mono (f := fun r : ℝ ↦ r ^ 2)
        (fun _ ↦ le_add_of_nonneg_left zero_le_one) (tendsto_pow_atTop two_ne_zero)
    simpa using (h.inv_tendsto_atTop.neg.div_const 2)
  have hs := integral_Ioi_of_hasDerivAt_of_nonneg'
    (g' := fun r ↦ r * (1 + r ^ 2)⁻¹ ^ 2) hd
    (fun r hr ↦ mul_nonneg (le_of_lt hr) (sq_nonneg _)) ht
  rw [hs]
  norm_num [g]

theorem fs_integral_euclidean {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
    (dim_model : Module.finrank ℝ F = 2) :
    (∫ y : F, (1 + ‖y‖ ^ 2)⁻¹ ^ 2) = Real.pi := by
  have hu : (volume : Measure F).real (Metric.ball 0 1) = Real.pi := by
    rw [measureReal_def,InnerProductSpace.volume_ball_of_dim_even (k := 1) dim_model]
    simp [Real.pi_pos.le]
  have hi := integral_fun_norm_addHaar (volume : Measure F)
    (fun r : ℝ ↦ (1 + r ^ 2)⁻¹ ^ 2)
  rw [hi,dim_model,hu]
  simp only [show (2:ℕ) - 1 = 1 by decide, pow_one, smul_eq_mul, radial_one, two_smul]
  ring

end KAWA
