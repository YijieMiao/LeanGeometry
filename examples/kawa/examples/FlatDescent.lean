module

public import CurveLevi
public import LeanGeometry.Geometry.Kahler.FirstChern
public import LeanGeometry.Geometry.Kahler.MetricTrace
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Descent of translation-invariant Euclidean Hermitian metrics, KAWA Example 3.13 -/

public section
noncomputable section
namespace KAWA

open Complex Filter Matrix
open scoped Topology Manifold ContDiff ComplexOrder
local notation "V" => (Fin 1 → ℂ)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X]

/-- The ordinary Euclidean potential has constant Levi matrix in dimension one. -/
private theorem euclidean_eval (z u v : V) :
    localDDC (fun w : V ↦ ‖w 0‖ ^ 2) z ![u,v] = 2 * (star u ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ v)).im := by
  have h : ContDiffAt ℝ 2 (fun w : V ↦ ‖w 0‖ ^ 2) z :=
    ContDiffAt.norm_sq ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0).contDiff.contDiffAt
  have he : leviMatrix (fderiv ℝ (fderiv ℝ (fun w : V ↦ ‖w 0‖ ^ 2)) z) = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, flat_levi, Matrix.one_apply_eq]
  conv_rhs => rw [← he, dotProduct_leviMatrix]
  exact extDeriv_dC_eq h u v

private def euclideanForm (X : Type*) [TopologicalSpace X] [ChartedSpace V X] : RawForm 1 X := by
  classical
  exact fun e z ↦ if z ∈ e.val.target then
    localDDC (fun w : V ↦ ‖w 0‖ ^ 2) 0 else 0

private theorem euclideanForm_apply (e : Chart 1 X) {z : V} (hz : z ∈ e.val.target) :
    euclideanForm X e z = localDDC (fun w : V ↦ ‖w 0‖ ^ 2) 0 := by
  simp only [euclideanForm, ite_eq_left hz]

private theorem euclideanForm_mem
    (ht : ∀ (e f : Chart 1 X) z, z ∈ e.val.target → e.val.symm z ∈ f.val.source →
      ∀ v, fderiv ℂ (f.val ∘ e.val.symm) z v = v) :
    euclideanForm X ∈ closedForms 1 X := by
  refine ⟨?_,?_,?_⟩
  · intro e z hz
    simp only [euclideanForm, ite_eq_right hz]
  · intro e z hz
    have h : euclideanForm X e =ᶠ[𝓝 z] (fun _ ↦ localDDC (fun w : V ↦ ‖w 0‖ ^ 2) 0) :=
      (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ euclideanForm_apply e hy
    refine ⟨contDiffAt_const.congr_of_eventuallyEq h, ?_, 1, Matrix.isHermitian_one, ?_⟩
    · rw [h.extDeriv_eq]
      simp [extDeriv]
      exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℝ (n := 2))
    · rw [euclideanForm_apply e hz]
      exact euclidean_eval 0
  · intro e f z hz hx u v
    rw [euclideanForm_apply e hz, euclideanForm_apply f (f.val.map_source hx),
      ht e f z hz hx u, ht e f z hz hx v]

variable [IsManifold 𝓘(ℂ, V) ω X] [T2Space X] [CompactSpace X]

/-- A complex curve with translational charts inherits every positive
constant Hermitian coefficient on ℂ. Its Ricci form vanishes identically. -/
theorem exists_flat_metric
    (ht : ∀ (e f : Chart 1 X) z, z ∈ e.val.target → e.val.symm z ∈ f.val.source →
      ∀ v, fderiv ℂ (f.val ∘ e.val.symm) z v = v) (r : ℝ) (hr : 0 < r) :
    ∃ (b : ↥(closedForms 1 X)) (hb : IsKahler b),
      (∀ (e : Chart 1 X) z, z ∈ e.val.target → metricMatrix b e z 0 0 = (r : ℂ)) ∧
      ricciForm b hb = 0 := by
  let a : ↥(closedForms 1 X) := ⟨euclideanForm X, euclideanForm_mem ht⟩
  have hm (e : Chart 1 X) (z : V) (hz : z ∈ e.val.target) (u v : V) :
      a.val e z ![u,v] = 2 * (star u ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ v)).im := by
    change euclideanForm X e z ![u,v] = _
    rw [euclideanForm_apply e hz, euclidean_eval]
  have ha : IsKahler a := (isKahler_iff_posDef a).mpr
    fun e z hz ↦ ⟨1, Matrix.PosDef.one, hm e z hz⟩
  let b := r • a
  have hb : IsKahler b := ha.smul hr
  have hcoef (e : Chart 1 X) (z : V) (hz : z ∈ e.val.target) :
      metricMatrix b e z 0 0 = (r : ℂ) := by
    unfold b
    rw [metricMatrix_smul, metricMatrix_eq_of_eval a e (hm e z hz),
      Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one]
  refine ⟨b,hb,hcoef,?_⟩
  apply Subtype.ext
  funext e z
  by_cases hz : z ∈ e.val.target
  · have he : (fun w ↦ Real.log (metricMatrix b e w).det.re) =ᶠ[𝓝 z] fun _ ↦ Real.log r := by
      filter_upwards [e.val.open_target.eventually_mem hz] with w hw
      rw [Matrix.det_fin_one, hcoef e w hw, ofReal_re]
    rw [ricciForm_apply hb e hz, localDDC_congr he]
    simp [localDDC, extDeriv]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℝ (n := 1))
  exact (ricciForm b hb).property.1 e z hz

end KAWA
