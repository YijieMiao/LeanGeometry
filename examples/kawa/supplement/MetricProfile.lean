module

public import SemiHessian
public import OpenMetricClock
public import WeightedSource
import all WeightedSource
import all OpenInitial
import all LeanGeometry.KahlerRicciFlow.FlowClass

/-!
# The scaled metric equation after removing a fixed profile

A single smooth polynomial covers both the initial profile and time
localization. All inverses are evaluated before the polynomial is applied.
-/

public section
noncomputable section
namespace KAWA.OpenDomain
open Matrix Complex Set Filter KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1800000

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => Matrix ι ι ℝ
local notation "D" => SourceLinearMap EU Mat
local notation "Der" => SourceLinearMap V Mat
local notation "d(" i ")" => (Pi.single (i : Fin n) (1 : ℂ))
local notation "H(" g "," z ")" => fderiv ℝ (fderiv ℝ g) z

/-- Quadratic term in independent variables, with the inverse metric
in the first slot. -/
@[expose] def inverseQuadratic (q : Mat × Der) : Mat :=
  -∑ k, ∑ l, q.1 k l •
    (((2 : ℂ)⁻¹ • (q.2 d(l) + I • q.2 (I • d(l)))) *
      (q.1 * ((2 : ℂ)⁻¹ • (q.2 d(k) - I • q.2 (I • d(k))))))

private theorem smooth_inverseQuadratic : ContDiff ℝ 1 (inverseQuadratic (n := n)) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [inverseQuadratic, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  fun_prop

/-- The variables are the inverse metric, cutoff, profile derivative,
principal contraction of the profile Hessian, and weighted derivative. -/
@[expose] def profileSource (L : EU ≃L[ℝ] V)
    (p : (Mat × ℝ × D × Mat) × D) : Mat :=
  inverseQuadratic (p.1.1, (p.2 + p.1.2.1 • p.1.2.2.1).comp L.symm.toContinuousLinearMap) +
    p.1.2.1 ^ 2 • p.1.2.2.2

theorem contDiff_profileSource (L : EU ≃L[ℝ] V) : ContDiff ℝ 1 (profileSource L) := by
  unfold profileSource
  apply ContDiff.add
  · apply ContDiff.comp smooth_inverseQuadratic
    fun_prop
  · fun_prop

theorem profile_source_eq (L : EU ≃L[ℝ] V) (G : EU → Mat) (b : EU → Mat)
    {z : EU} (hg : DifferentiableAt ℝ G z) (hb : DifferentiableAt ℝ b z)
    (a : M) (r : ℝ) :
    r ^ 2 • (metricHeatSource (G z)
      ((fderiv ℝ G z).comp L.symm.toContinuousLinearMap) + matrixLap a H(b,z)) =
    profileSource L (((G z)⁻¹,r,fderiv ℝ b z,matrixLap a H(b,z)),
      r • fderiv ℝ (fun y ↦ G y - b y) z) := by
  erw [smul_add, fderiv_fun_sub hg hb]
  unfold profileSource
  dsimp only
  erw [smul_sub, sub_add_cancel]
  exact congrArg (fun A : Mat ↦ A + r^2 • matrixLap a H(b,z))
    (source_weight (G z) ((fderiv ℝ G z).comp L.symm.toContinuousLinearMap) r)

/-- The geometric forcing expressed in real coordinates before profile removal. -/
@[expose] def coordinateSource (L : EU ≃L[ℝ] V) (G : ℝ → EU → Mat) (t : ℝ) (x : EU) :
    Mat :=
  metricHeatSource (G t x) ((fderiv ℝ (G t) x).comp L.symm.toContinuousLinearMap)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
  {a : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {τ : ℝ≥0∞}

/-- A fixed profile, possibly zero, may be subtracted throughout any
translated closed interval including its boundary times. -/
theorem IsKahlerRicciFlowOn.profile_equation (hw : IsKahlerRicciFlowOn a w τ)
    (e : Chart n X) (L : EU ≃L[ℝ] V) {x : EU} (hx : L x ∈ e.val.target)
    {s t : ℝ} {T : ℝ≥0} (hs : 0 ≤ s) (hT : ENNReal.ofReal (s + T) < τ)
    (ht : t ∈ Icc 0 (T : ℝ)) {b : EU → Mat} (hb : ContDiffAt ℝ 3 b x) :
    let G := fun r ↦ metricMatrix (w (s + r)) e ∘ L
    let A := complexHeatMatrix L (G t x)
    HasDerivWithinAt (fun z ↦ G z x - b x)
      (matrixLap A H((fun y ↦ G t y - b y),x) +
        (coordinateSource L G t x + matrixLap A H(b,x))) (Icc 0 (T : ℝ)) t := by
  intro G A
  have hst : 0 ≤ s + (T : ℝ) := add_nonneg hs T.coe_nonneg
  obtain ⟨S,hS,hτ⟩ := KAWA.IsKahlerRicciFlowOn.finite_interval hst hT
  have hmap : MapsTo (fun z ↦ s + z) (Icc 0 (T : ℝ)) (Ico 0 S) :=
    fun _ hz ↦ ⟨add_nonneg hs hz.1, (add_le_add_right hz.2 s).trans_lt hS.2⟩
  have hd := (hw S (hst.trans_lt hS.2) hτ).hasDerivWithinAt_metricMatrix_heat (hmap ht) e L hx
  have htime : HasDerivWithinAt (fun z ↦ s + z) 1 (Icc 0 (T : ℝ)) t :=
    ((hasDerivAt_id t).const_add s).hasDerivWithinAt
  have h := hd.scomp t htime hmap
  rw [one_smul] at h
  have hg : ContDiffAt ℝ 2 (G t) x :=
    ((metricMatrix_smooth _ e hx).of_le (by simp)).comp x L.contDiff.contDiffAt
  have he : coordinateSource L G t x =
      metricHeatSource (G t x) (fderiv ℝ (metricMatrix (w (s+t)) e) (L x)) := by
    have hy : (G t) ∘ L.symm = metricMatrix (w (s+t)) e := by ext y; simp [G]
    unfold coordinateSource
    have hgd : DifferentiableAt ℝ (G t) (L.symm (L x)) := by
      rw [L.symm_apply_apply]
      exact hg.differentiableAt (by norm_num)
    have H₂ := fderiv_comp (L x) hgd L.symm.differentiableAt
    rw [hy,L.symm.fderiv,L.symm_apply_apply] at H₂
    exact congrArg (metricHeatSource (G t x)) H₂.symm
  rw [he]
  exact equation_sub hg hb h

end KAWA.OpenDomain
