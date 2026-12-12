module

public import KawaQin.NefTrace
import LeanWorkspace.KAWA.SpeedBarrier
import LeanWorkspace.KAWA.DeterminantOrder
import Mathlib.Tactic.Module

/-!
# Volume comparison on Kähler and nef rays in KAWA §6.2

Choose a positive representative for each Kähler class. Comparing their
determinants and using invariance of the top intersection proves monotonicity.
A single comparison factor for two backgrounds works along every nef ray.
-/

public section
namespace KAWA
open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder MatrixOrder
attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w v a b c : ↥(closedForms n X)}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

local notation "V" => Fin n → ℂ
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

/-- Monotonicity for Kähler classes, without requiring that the given forms
themselves be positive. -/
theorem topPowerIntegral_le_add (hw : IsKahler w)
    (ha : classOf n X a ∈ kahlerCone n X) (hb : classOf n X b ∈ kahlerCone n X) :
    topPowerIntegral hw a ≤ topPowerIntegral hw (a + b) := by
  obtain ⟨a',ha',ea⟩ := ha
  obtain ⟨b',hb',eb⟩ := hb
  have e : classOf n X (a' + b') = classOf n X (a + b) := by
    rw [map_add, ea, eb, map_add]
  rw [← topPowerIntegral_eq_of_class_eq hw ea, ← topPowerIntegral_eq_of_class_eq hw e]
  let : IsFiniteMeasure μ(hw) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hi (f : ↥(closedForms n X)) : Integrable (relativeDet hw f) μ(hw) :=
    (continuous_relativeDet hw f).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold topPowerIntegral
  apply mul_le_mul_of_nonneg_left _ (factorial_pos_real n).le
  apply integral_mono (hi _) (hi _)
  intro x
  have hx : x ∈ (achart V x).val.source := mem_chart_source _ _
  have hz := (achart V x).val.map_source hx
  unfold relativeDet
  rw [metricMatrix_add]
  apply div_le_div_of_nonneg_right _ (metricMatrix_det_pos hw _ hz).le
  exact (Complex.le_def.mp (det_le_det_of_posDef (metricMatrix_posDef ha' _ hz)
    (le_add_of_nonneg_right (metricMatrix_posDef hb' _ hz).posSemidef.nonneg))).1

/-- Homogeneity extends to all real multiples and all closed representatives. -/
theorem topPowerIntegral_smul (hw : IsKahler w) (a : ↥(closedForms n X)) (r : ℝ) :
    topPowerIntegral hw (r • a) = r ^ n * topPowerIntegral hw a := by
  have he : relativeDet hw (r • a) = fun x ↦ r ^ n * relativeDet hw a x := by
    funext x
    rw [relativeDet, relativeDet, metricMatrix_smul, Matrix.det_smul_of_tower,
      Fintype.card_fin, Complex.smul_re, smul_eq_mul, mul_div_assoc]
  rw [topPowerIntegral, topPowerIntegral, he, integral_const_mul, mul_left_comm]

/-- Uniform comparison, with the constant fixed before the nef class and time. -/
theorem topPowerIntegral_uniform_nef_ray_le (hw : IsKahler w) (hv : IsKahler v) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ↥(closedForms n X), IsNef n X (classOf n X c) →
      ∀ t : ℝ, 0 ≤ t →
        topPowerIntegral hw (w + t • c) ≤ C * topPowerIntegral hv (v + t • c) := by
  obtain ⟨s,hs,h⟩ := negative_background_time hv w
  have hs' : 0 < (-s)⁻¹ := inv_pos.mpr (neg_pos.mpr hs)
  let r := (-s)⁻¹ + 1
  have hr : 0 < r := add_pos hs' one_pos
  have hp : IsKahler (r • v - w) := by
    have he : (-s)⁻¹ * s = -1 := by rw [inv_neg, neg_mul, inv_mul_cancel₀ hs.ne]
    have hh := (h.smul hs').add hv
    rw [smul_add, smul_smul, he] at hh
    convert hh using 1
    unfold r
    module
  refine ⟨r ^ n, pow_pos hr _, ?_⟩
  intro c hc t ht
  have hdiff := kahler_ray_of_nef hp hc ((-s)⁻¹ * t) (mul_nonneg hs'.le ht)
  have hle := topPowerIntegral_le_add hw (kahler_ray_of_nef hw hc t ht) hdiff
  rw [show w + t • c + (r • v - w + ((-s)⁻¹ * t) • c) = r • (v + t • c)
    by unfold r; module, topPowerIntegral_smul, topPowerIntegral_independent hw hv (v + t • c)] at hle
  exact hle

/-- At a specified nef slope, the comparison constant is uniform over all t ≥ 0. -/
theorem topPowerIntegral_nef_ray_le (hw : IsKahler w) (hv : IsKahler v)
    (hc : IsNef n X (classOf n X c)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      topPowerIntegral hw (w + t • c) ≤ C * topPowerIntegral hv (v + t • c) := by
  obtain ⟨C,hC,h⟩ := topPowerIntegral_uniform_nef_ray_le hw hv
  exact ⟨C,hC,h c hc⟩

end KAWA
