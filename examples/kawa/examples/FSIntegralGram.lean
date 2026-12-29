module

public import LeanGeometry.Geometry.Kahler.VolumeRigidity
public import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Real volume normalization for KAWA Example 3.12 -/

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

private theorem haar_gram {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (b : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F) :
    (volume : Measure F) = ENNReal.ofReal (Real.sqrt (Matrix.gram ℝ b).det) • b.addHaar := by
  let o := b.orientation
  let u := stdOrthonormalBasis ℝ F
  let : Fact (Module.finrank ℝ F = Module.finrank ℝ F) := ⟨rfl⟩
  have hv : (volume : Measure F) b.parallelepiped =
      ENNReal.ofReal |u.toBasis.det b| := by
    rw [← o.measure_eq_volume]
    change o.volumeForm.measure (parallelepiped b) = _
    rw [AlternatingMap.measure_parallelepiped,o.volumeForm_robust' u]
  rw [b.addHaar_def]
  refine (Measure.addHaarMeasure_unique volume b.parallelepiped).trans ?_
  rw [hv,Matrix.gram_eq_conjTranspose_mul u,Matrix.det_mul,Matrix.det_conjTranspose,
    star_trivial,← sq,Real.sqrt_sq_eq_abs]
  rfl

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

private theorem fs_haar_normalization :
    let b := (chartModelBasis E).map (euclideanModelEquiv 1).symm.toLinearEquiv
    (2 : ℝ≥0∞) • (volume : Measure E) =
      ENNReal.ofReal (Real.sqrt (realGram b 1).det) • (modelHaar («E» := E)) := by
  intro b
  have hd : Module.finrank ℝ E = 2 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E]
    simp [Complex.finrank_real_complex]
  have he : realGram b 1 = (2 : ℝ) • Matrix.gram ℝ (chartModelBasis E) := by
    ext i j
    rw [realGram,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.gram_apply,
      Matrix.one_mulVec]
    congr 1
    rw [PiLp.inner_apply]
    simp [dotProduct,b,mul_comm]
  rw [he,Matrix.det_smul,Fintype.card_fin,congrArg (fun i ↦ (2:ℝ)^i) hd,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_mul (by norm_num),
    haar_gram (chartModelBasis E),smul_smul]
  norm_num [modelHaar]

end KAWA
