module

public import LeanGeometry.Geometry.Kahler.TopPower
public import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
public import CTChartMeasure
public import CTAnalyticIntegrable
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Integrability of a weak logarithmic model against every smooth volume -/

public section
noncomputable section
namespace KAWA.CT
open MeasureTheory DifferentialGeometry Metric Set Filter IsManifold
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.Measure
open scoped Topology Manifold ContDiff ENNReal
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
attribute [local instance] realEuclideanModel_manifold
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure J X (realMetric h)
local notation "ν" => modelHaar («E» := E)
set_option maxHeartbeats 1800000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {u : X → WithBot ℝ}

omit [CompactSpace X] [T2Space X] in
theorem analytic_in_extChart (x : X) {f : X → ℂ} {y : E}
    (hy : y ∈ (extChartAt J x).target)
    (hf : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,ℂ) ω f ((extChartAt J x).symm y)) :
    AnalyticAt ℂ (f ∘ (extChartAt J x).symm) y := by
  let L := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)
  have hy' : L y ∈ (chartAt V x).target := by
    rw [extChartAt_target] at hy
    exact hy.1
  have hm := subset_maximalAtlas (I := 𝓘(ℂ,V)) (n := ω) (achart V x).property
  change ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,ℂ) ω f ((chartAt V x).symm (L y)) at hf
  have h : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,ℂ) ω (f ∘ (chartAt V x).symm) (L y) :=
    hf.comp (L y) (contMDiffAt_symm_of_mem_maximalAtlas hm hy')
  exact (contMDiffAt_iff_contDiffAt.mp h).analyticAt.comp (L.analyticAt y)

omit [CompactSpace X] [T2Space X] in
/-- Recenter on a finite point to use Jensen. The new closed ball remains
in the original coordinate patch and contains the original point in its interior. -/
theorem local_model_ball (x : X) (h : WeakModelAt n u x) (hd : x ∈ closure {z | u z ≠ ⊥}) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ (extChartAt J x).target ∧ K ∈ 𝓝 (extChartAt J x x) ∧
      (∀ᵐ y ∂(ν).restrict K, u ((extChartAt J x).symm y) ≠ ⊥) ∧
      IntegrableOn ((fun z ↦ (u z).unbotD 0) ∘ (extChartAt J x).symm) K ν := by
  let e := extChartAt J x
  let z := e x
  obtain ⟨N,_,δ,_,f,hf,g,hg,he⟩ := h
  have hs : Tendsto e.symm (𝓝 z) (𝓝 x) := by
    have hx := (continuousAt_extChartAt_symm (I := J) x).tendsto
    rw [(extChartAt J x).left_inv (mem_extChartAt_source x)] at hx
    exact hx
  obtain ⟨r,hr,hs'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (extChartAt_target_mem_nhds (I := J) x)
      (hs.eventually (hf.and (hg.and he))))
  have hc : ∀ᶠ a in 𝓝 x, e a ∈ ball z (r/2) ∧ a ∈ e.source := by
    exact inter_mem ((continuousAt_extChartAt (I := J) x).preimage_mem_nhds
      (ball_mem_nhds z (half_pos hr))) (by
        rw [show e.source = (chartAt V x).source from extChartAt_source J x]
        exact (chartAt V x).open_source.mem_nhds (mem_chart_source V x))
  obtain ⟨b,hb,hb',hbx⟩ := ((mem_closure_iff_frequently.mp hd).and_eventually hc).exists
  let K := closedBall (e b) (r/2)
  have hl : K ⊆ closedBall z r :=
    closedBall_subset_closedBall' (by have hh := mem_ball.mp hb'; linarith)
  have ht : K ⊆ e.target := fun _ hy ↦ (hs' (hl hy)).1
  have hk : K ∈ 𝓝 z := closedBall_mem_nhds_of_mem (by
    rw [mem_ball,dist_comm]; exact mem_ball.mp hb')
  refine ⟨K,isCompact_closedBall _ _,ht,hk,?_⟩
  let F : Fin N → E → ℂ := fun i ↦ f i ∘ e.symm
  have hF (i : Fin N) : AnalyticOnNhd ℂ (F i) K :=
    fun _ hy ↦ analytic_in_extChart x (ht hy) ((hs' (hl hy)).2.1 i)
  have hG : ContinuousOn (g ∘ e.symm) K :=
    fun y hy ↦ ((hs' (hl hy)).2.2.1).comp_continuousWithinAt
      ((continuousOn_extChartAt_symm x).mono ht y hy)
  have hE (y : E) (hy : y ∈ K) :
      (u ∘ e.symm) y = poleLog δ (squareSum F y) + ↑((g ∘ e.symm) y) :=
    (hs' (hl hy)).2.2.2
  exact model_integrable ν (half_pos hr) hF hG hE (by
    change u (e.symm (e b)) ≠ ⊥
    rw [e.left_inv hbx]; exact hb)

theorem weakModel_integrable (hp : IsKahler p) (hm : ∀ x, WeakModelAt n u x)
    (hd : Dense {x | u x ≠ ⊥}) :
    Integrable (fun x ↦ (u x).unbotD 0) μ(hp) ∧ ∀ᵐ x ∂μ(hp), u x ≠ ⊥ := by
  have hc := continuous_iff_continuousAt.mpr (fun x ↦ (hm x).continuousAt)
  have hm' : Measurable (fun x ↦ (u x).unbotD 0) := by
    have he : (fun x ↦ (u x).unbotD 0) = Real.log ∘ singularExp ∘ u := by
      funext x
      rcases eq_or_ne (u x) ⊥ with h|h
      · simp [h,singularExp_bot]
      obtain ⟨s,hs⟩ := WithBot.ne_bot_iff_exists.mp h
      simp [← hs,singularExp_coe]
    rw [he]
    exact (continuous_singularExp_of_upperSemicontinuous hc.upperSemicontinuous
      (fun _ _ ↦ hc.continuousAt)).measurable.log
  choose K hk ht hn ha hi using (fun x ↦ local_model_ball x (hm x) (hd x))
  let W := fun x ↦ (extChartAt J x).symm '' K x
  have hw (x : X) : W x ∈ 𝓝 x := compact_chart_mem x (hn x)
  constructor
  · have hl : LocallyIntegrable (fun x ↦ (u x).unbotD 0) μ(hp) :=
      fun x ↦ ⟨W x,hw x,compact_chart_integrable hp x (hk x) (ht x) hm' (hi x)⟩
    exact integrableOn_univ.mp ((locallyIntegrable_iff.mp hl) univ isCompact_univ)
  have hmeas (x : X) : MeasurableSet (W x) :=
    ((hk x).image_of_continuousOn ((continuousOn_extChartAt_symm x).mono (ht x))).measurableSet
  have hae (x : X) : ∀ᵐ y ∂μ(hp), y ∈ W x → u y ≠ ⊥ := by
    apply (ae_restrict_iff' (hmeas x)).mp
    exact compact_chart_ae hp x (hk x) (ht x) (S := {z | u z = ⊥})
      (isClosed_eq hc continuous_const).measurableSet (ha x)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ interior (W x))
    (fun _ ↦ isOpen_interior) (fun x _ ↦ mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hw x)⟩)
  filter_upwards [ae_all_iff.mpr (fun x : ↥s ↦ hae x.val)] with y hy
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hs (mem_univ y))
  obtain ⟨hxs,hxy⟩ := mem_iUnion.mp hx
  exact hy ⟨x,hxs⟩ (interior_subset hxy)


/-- KAWA 4.9 uses L¹ with respect to a smooth positive volume. One
representative works simultaneously for all choices of the volume. -/
theorem weakModel_volume (hp : IsKahler p) (hm : ∀ x, WeakModelAt n u x)
    (hd : Dense {x | u x ≠ ⊥}) (Ω : PositiveVolume n X) :
    Integrable (fun x ↦ (u x).unbotD 0) (positiveVolumeMeasure hp Ω) ∧
    ∀ᵐ x ∂positiveVolumeMeasure hp Ω, u x ≠ ⊥ := by
  obtain ⟨hi,ha⟩ := weakModel_integrable hp hm hd
  let D := fun x ↦ (Nat.factorial n : ℝ) * Real.exp (volumeLogRatio Ω (kahlerVolume p hp) x)
  have hc : Continuous D := continuous_const.mul
    (volumeLogRatio Ω (kahlerVolume p hp)).contMDiff.continuous.rexp
  have hn (x : X) : 0 ≤ D x := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  refine ⟨?_,(withDensity_absolutelyContinuous μ(hp) (fun x ↦ ENNReal.ofReal (D x))).ae_le ha⟩
  change Integrable _ (μ(hp).withDensity (fun x ↦ ENNReal.ofReal (D x)))
  rw [integrable_withDensity_iff (f := fun x ↦ ENNReal.ofReal (D x))
    (ENNReal.measurable_ofReal.comp hc.measurable) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _)]
  exact integrableOn_univ.mp (hi.integrableOn.mul_continuousOn hc.continuousOn isCompact_univ)

end KAWA.CT
