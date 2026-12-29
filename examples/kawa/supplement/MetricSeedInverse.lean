module

public import MetricSeedPolynomials
public import OpenFields
import all OpenMetricClock

/-!
# Smoothness of the inverse on a translated closed time interval

Pointwise nonsingularity suffices to invert a local smooth extension.
The extension need not be invertible away from the evaluation point.
All spatial derivative formulas are computed with respect to real
coordinates and the time faces are kept in the domain.
-/

public section
noncomputable section
namespace KAWA
open Matrix Complex Set Filter Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder Topology NNReal ENNReal

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1400000

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smooth_inv_at {G : E → Mat} {x : E} (h : ContDiffAt ℝ ∞ G x)
    (hn : (G x).det ≠ 0) : ContDiffAt ℝ ∞ (fun y ↦ (G y)⁻¹) x := by
  have he (i j : Fin n) : ContDiffAt ℝ ∞ (fun y ↦ G y i j) x :=
    contDiffAt_pi.mp (contDiffAt_pi.mp h i) j
  have hd : ContDiffAt ℝ ∞ (fun y ↦ (G y).det) x := by
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul
      (contDiffAt_prod fun i _ ↦ he (σ i) i)
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv',adjugate_apply]
  refine (hd.inv hn).mul ?_
  simp only [det_apply']
  refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun k _ ↦ ?_)
  by_cases h' : σ k = j
  · simp only [updateRow_apply,h',ite_true]
    exact contDiffAt_const
  simp only [updateRow_apply,ite_eq_right h']
  exact he (σ k) k

/-- Inverse matrices inherit the same local smooth extensions along a
product domain whenever the determinant is nonzero on that domain. -/
theorem LocallySmoothOnProduct.matrix_inv {J : Set ℝ} {U : Set E} {G : ℝ → E → Mat}
    (h : LocallySmoothOnProduct J U G) (hn : ∀ t ∈ J, ∀ x ∈ U, (G t x).det ≠ 0) :
    LocallySmoothOnProduct J U (fun t x ↦ (G t x)⁻¹) := by
  intro t x ht hx
  obtain ⟨H,hH,he⟩ := h t x ht hx
  have htx : G t x = H (t,x) := he.eq_of_nhdsWithin ⟨ht,hx⟩
  have hh : (H (t,x)).det ≠ 0 := by rw [← htx]; exact hn t ht x hx
  refine ⟨fun p ↦ (H p)⁻¹,smooth_inv_at hH hh,?_⟩
  filter_upwards [he] with p hp using congrArg (fun A : Mat ↦ A⁻¹) hp

end General

namespace OpenDomain
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}
  {τ : ℝ≥0∞} {s : ℝ} {T : ℝ≥0}
local notation "J" => Icc (0 : ℝ) (T : ℝ)

/-- The inverse of a translated metric has local smooth extensions on
the entire preimage of the chart target. -/
theorem IsKahlerRicciFlowOn.shifted_inverse_smooth (hw : IsKahlerRicciFlowOn w₀ w τ)
    (e : Chart n X) (L : EU ≃L[ℝ] V) (hs : 0 ≤ s) (hτ : ENNReal.ofReal (s+T) < τ) :
    LocallySmoothOnProduct J (L ⁻¹' e.val.target)
      (fun t x ↦ (metricMatrix (w (s+t)) e (L x))⁻¹) := by
  apply (hw.shifted_metric_smooth e L hs hτ).matrix_inv
  intro t ht x hx
  have hw' := flow_slice hw (add_nonneg hs ht.1)
    ((ENNReal.ofReal_mono (add_le_add_right ht.2 s)).trans_lt hτ)
  exact (metricMatrix_posDef hw' e hx).det_pos.ne'

/-- The chain rule converts the chart derivative of the inverse metric
to the same Euclidean coordinates as the parabolic system. -/
theorem seed_inverse_derivative {g : ↥(closedForms n X)} (hg : IsKahler g)
    (e : Chart n X) (L : EU ≃L[ℝ] V) {x : EU} (hx : L x ∈ e.val.target) :
    let G := fun z ↦ metricMatrix g e (L z)
    fderiv ℝ (fun z ↦ (G z)⁻¹) x = seedInverseGradient ((G x)⁻¹,G x,fderiv ℝ G x) := by
  intro G
  have h := ((metricMatrix_inv_differentiableAt hg e hx).hasFDerivAt.comp x
    L.toContinuousLinearMap.hasFDerivAt).fderiv
  have hd := (((metricMatrix_smooth g e hx).differentiableAt (by simp)).hasFDerivAt.comp x
    L.toContinuousLinearMap.hasFDerivAt).fderiv
  apply ContinuousLinearMap.ext
  intro v
  change fderiv ℝ (fun z ↦ (G z)⁻¹) x v = -((G x)⁻¹ * fderiv ℝ G x v * (G x)⁻¹)
  unfold G
  erw [h,hd]
  exact metricMatrix_inv_fderiv hg e hx (L v)

end OpenDomain
end KAWA
