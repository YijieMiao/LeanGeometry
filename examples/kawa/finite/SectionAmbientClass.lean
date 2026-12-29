module

public import SectionExceptionalMass
public import RuledIntersection
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! # The exceptional curve test for all semipositive representatives of a

The class a is the normalized pullback hyperplane class on the blowup
in Example 3.16. Its exceptional period vanishes. The restricted form is
semipositive on a compact curve, so its zero integral makes every local
coefficient zero. This argument applies to all semipositive representatives.
-/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter IsManifold
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
local notation "J" => 𝓘(ℂ, V)
open MeasureTheory Matrix
open scoped ComplexOrder ENNReal
local notation "P" => OnePoint ℂ
local notation "U" => (Fin 1 → ℂ)
variable {q : ↥(closedForms 2 Surface)}
set_option maxHeartbeats 1150000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

theorem normalized_ambient_semipositive (f : Chart 2 Surface) {z : V} (hz : z ∈ f.val.target) :
    (metricMatrix ((2 * Real.pi)⁻¹ • ambientForm) f z).PosSemidef := by
  let A := metricMatrix ((2 * Real.pi)⁻¹ • ambientForm) f z
  let B := metricMatrix baseForm f z
  have hc : Continuous (fun s : ℝ ↦ A + s • B) := continuous_const.add (continuous_id.smul continuous_const)
  have hl : Tendsto (fun s : ℝ ↦ A + s • B) (𝓝[>] 0) (𝓝 A) := by
    simpa only [zero_smul,add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine IsClosed.mem_of_tendsto isClosed_setOfPred_posSemidef hl ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h := (metricMatrix_posDef
    (weighted_kahler (show 0 < (2 * Real.pi)⁻¹ by positivity) hs) f hz).posSemidef
  rw [metricMatrix_add,metricMatrix_smul s] at h
  exact h

section Curve

open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] realEuclideanModel_manifold
variable {X : Type*} [TopologicalSpace X] [ChartedSpace U X]
  [IsManifold 𝓘(ℂ,U) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms 1 X)}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- On a compact curve a nonnegative continuous density with integral
zero vanishes everywhere, by positivity of volume on open sets. -/
theorem curve_coefficient_zero (hb : IsKahler b)
    (hp : ∀ (f : Chart 1 X) z, z ∈ f.val.target → 0 ≤ metricMatrix p f z 0 0)
    (hzero : topPowerIntegral hb p = 0) (f : Chart 1 X) {z : U} (hz : z ∈ f.val.target) :
    metricMatrix p f z 0 0 = 0 := by
  let μ := riemannianVolumeMeasure (realEuclideanModel 1) X (realMetric hb)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  have hn (x : X) : 0 ≤ relativeDet hb p x := by
    let e := achart U x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    rw [relativeDet_chart hb p e hx,Matrix.det_fin_one]
    exact div_nonneg (Complex.nonneg_iff.mp (hp e _ (e.val.map_source hx))).1
      (metricMatrix_det_pos hb e (e.val.map_source hx)).le
  have hξ : relativeDet hb p (f.val.symm z) = 0 := by
    by_contra he
    have hc := continuous_relativeDet hb p
    have hi := integral_pos_of_integrable_nonneg_ne_zero (μ := μ) hc
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hn he
    exact (mul_pos (factorial_pos_real 1) hi).ne' hzero
  rw [relativeDet_chart hb p f (f.val.map_target hz),f.val.right_inv hz,Matrix.det_fin_one,
    div_eq_zero_iff] at hξ
  exact Complex.ext (hξ.resolve_right (metricMatrix_det_pos hb f hz).ne')
    (Complex.nonneg_iff.mp (hp f z hz)).2.symm

end Curve

/-- The period of a semipositive form on the exceptional section controls
its tangential coefficient at every point, in both finite affine charts. -/
theorem exceptional_entry_zero_of_period
    (hq : ∀ (f : Chart 2 Surface) z, z ∈ f.val.target → (metricMatrix q f z).PosSemidef)
    (h : period false q = 0) (i : Bool) (z : V) (hz : z 1 = 0) :
    metricMatrix q (chart i false) z 0 0 = 0 := by
  have hp (f : Chart 1 P) (y : U) (_ : y ∈ f.val.target) :
      0 ≤ metricMatrix (restrictForm false q) f y 0 0 := by
    rw [restrictForm_matrix]
    exact (hq _ _ (by rw [target_eq]; trivial)).diag_nonneg
  obtain ⟨e,he⟩ : ∃ e : Chart 1 P, sphereIndex e = i := by
    cases i
    · exact ⟨Sphere.reciprocal,sphereIndex_reciprocal⟩
    exact ⟨Sphere.finite,sphereIndex_finite⟩
  let u : U := fun _ ↦ z 0
  have hu : axis u = z := by
    rw [axis_apply]
    funext j
    fin_cases j
    · rfl
    exact hz.symm
  have h0 := curve_coefficient_zero Sphere.fubiniStudy_kahler hp h e
    (show u ∈ e.val.target by rw [Sphere.target_eq]; trivial)
  rwa [restrictForm_matrix,he,hu] at h0

theorem exceptional_zero_mass_of_period
    (hq : ∀ (f : Chart 2 Surface) z, z ∈ f.val.target → (metricMatrix q f z).PosSemidef)
    (h : period false q = 0) : regularMass q (range exceptional) = 0 :=
  exceptional_zero_mass_of_entry (exceptional_entry_zero_of_period hq h)

theorem exceptional_zero_mass_of_class
    (hq : ∀ (f : Chart 2 Surface) z, z ∈ f.val.target → (metricMatrix q f z).PosSemidef)
    (hclass : classOf 2 Surface q = a) : regularMass q (range exceptional) = 0 := by
  have he : classOf 2 Surface q = (1 : ℝ) • a + (0 : ℝ) • b := by
    rw [hclass,one_smul,zero_smul,add_zero]
  exact exceptional_zero_mass_of_period hq (by rw [(periods he).1,neg_zero])

end KAWA.Ruled
