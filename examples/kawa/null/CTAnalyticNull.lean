module

public import LeanGeometry.Geometry.Kahler.TopPower
public import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
public import CTGlobalIntegrability
public import CTAnalyticIntegrable
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Analytic subsets with dense complement have zero volume, including singular points -/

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

section Euclidean
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [MeasurableSpace B] [BorelSpace B]

/-- Only one-dimensional analyticity is needed in the zero-set argument. -/
theorem ae_ne_of_holomorphic (m : Measure B) [m.IsAddHaarMeasure]
    {F : B → ℂ} {U : Set B} (ho : IsOpen U) (h : DifferentiableOn ℂ F U)
    {a : B} {R : ℝ} (hr : 0 < R) (hs : closedBall a R ⊆ U) (ha : F a ≠ 0) :
    ∀ᵐ y ∂m.restrict (closedBall a R), F y ≠ 0 := by
  have hc := h.continuousOn.mono hs
  obtain ⟨L,hL⟩ := (isCompact_closedBall a R).exists_bound_of_continuousOn hc
  let C := (∫ _ : ℝ in Ioc 0 (2 * Real.pi), 2 * Real.log (max 1 L)) -
    (2 * Real.pi) * Real.log ‖F a‖
  refine (LocalRegularization.ae_ne_zero_and_integrableOn_log_norm m hr hc (C := C) ?_).1
  intro y hy
  let P : ℂ → B := fun z ↦ a + z • (y - a)
  have hm : MapsTo P (closedBall 0 1) (closedBall a R) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm] at hz hy ⊢
    rw [sub_zero] at hz
    simp only [P,add_sub_cancel_left,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hy
  have hp : Differentiable ℂ P := by unfold P; fun_prop
  have hd : DifferentiableOn ℂ (F ∘ P) (P ⁻¹' U) :=
    h.comp hp.differentiableOn (mapsTo_preimage _ _)
  have hh : AnalyticOnNhd ℂ (F ∘ P) (closedBall 0 1) :=
    (hd.analyticOnNhd (ho.preimage hp.continuous)).mono fun _ hz ↦ hs (hm hz)
  have he : (F ∘ P) 0 = F a := by simp [P]
  have ht := angular_log hh (he ▸ ha : (F ∘ P) 0 ≠ 0) (le_max_left 1 L) fun z hz ↦
    (hL _ (hm (sphere_subset_closedBall hz))).trans (le_max_right 1 L)
  rw [he] at ht
  exact ht

end Euclidean

variable {A : Set X}

omit [T2Space X] [CompactSpace X] in
private theorem diff_in_extChart (x : X) {f : X → ℂ} {y : E}
    (hy : y ∈ (extChartAt J x).target)
    (hf : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,ℂ) f ((extChartAt J x).symm y)) :
    DifferentiableAt ℂ (f ∘ (extChartAt J x).symm) y := by
  let L := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)
  have hy' : L y ∈ (chartAt V x).target := by
    rw [extChartAt_target] at hy
    exact hy.1
  have hm := subset_maximalAtlas (I := 𝓘(ℂ,V)) (n := ω) (achart V x).property
  change MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,ℂ) f ((chartAt V x).symm (L y)) at hf
  have h : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,ℂ) (f ∘ (chartAt V x).symm) (L y) :=
    hf.comp (L y) ((contMDiffAt_symm_of_mem_maximalAtlas hm hy').mdifferentiableAt (by simp))
  exact h.differentiableAt.comp y (L.differentiableAt)

private theorem local_analytic_ae (hp : IsKahler p)
    (h : IsAnalyticSubvariety V A) (hd : Dense Aᶜ) (x : X) :
    ∃ W ∈ 𝓝 x, ∀ᵐ y ∂μ(hp), y ∈ W → y ∉ A := by
  by_cases hx : x ∈ A
  case neg => exact ⟨Aᶜ,h.1.isOpen_compl.mem_nhds hx,.of_forall fun _ hy ↦ hy⟩
  obtain ⟨U,ho,hU,N,_,f,hf,he⟩ := h.2 x hx
  let e := extChartAt J x
  let z := e x
  have hs : Tendsto e.symm (𝓝 z) (𝓝 x) := by
    have ht := (continuousAt_extChartAt_symm (I := J) x).tendsto
    rw [(extChartAt J x).left_inv (mem_extChartAt_source x)] at ht
    exact ht
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (extChartAt_target_mem_nhds (I := J) x) (show e.symm ⁻¹' U ∈ 𝓝 z from hs.eventually (ho.eventually_mem hU)))
  have hc : ∀ᶠ b in 𝓝 x, e b ∈ ball z (r/3) ∧ b ∈ e.source := by
    exact inter_mem ((continuousAt_extChartAt (I := J) x).preimage_mem_nhds
      (ball_mem_nhds z (by positivity : 0 < r/3))) (by
        rw [show e.source = (chartAt V x).source from extChartAt_source J x]
        exact (chartAt V x).open_source.mem_nhds (mem_chart_source V x))
  obtain ⟨b,hn,hb',hbx⟩ := ((mem_closure_iff_frequently.mp (hd x)).and_eventually hc).exists
  let K := closedBall (e b) (r/3)
  have ht : K ⊆ ball z r := by
    intro y hy
    rw [mem_ball]
    have hy' := mem_closedBall.mp hy
    have hh := mem_ball.mp hb'
    change dist y (e b) ≤ r/3 at hy'
    linarith [dist_triangle y (e b) z]
  have hk : IsCompact K := isCompact_closedBall _ _
  have hkt : K ⊆ e.target := fun _ hy ↦ (hb (ht hy)).1
  have hkn : K ∈ 𝓝 z := closedBall_mem_nhds_of_mem (by
    rw [mem_ball,dist_comm]; exact mem_ball.mp hb')
  have hbu : b ∈ U := by
    have h' : e.symm (e b) ∈ U := (hb (ht (mem_closedBall_self (by positivity)))).2
    rwa [e.left_inv hbx] at h'
  obtain ⟨i,hi⟩ : ∃ i, f i b ≠ 0 := by
    apply not_forall.mp
    intro hh
    have ha : b ∈ A ∩ U := by rw [he]; exact ⟨hbu,hh⟩
    exact hn ha.1
  have he' : DifferentiableOn ℂ (f i ∘ e.symm) (ball z r) := by
    intro y hy
    exact (diff_in_extChart x (hb hy).1 ((hf i).mdifferentiableAt
      (ho.mem_nhds (hb hy).2))).differentiableWithinAt
  have hn' := ae_ne_of_holomorphic ν isOpen_ball he' (by positivity : 0 < r/3) ht
    (by rw [Function.comp_apply,e.left_inv hbx]; exact hi)
  have hm : MeasurableSet (e.symm '' K) :=
    (hk.image_of_continuousOn ((continuousOn_extChartAt_symm x).mono hkt)).measurableSet
  refine ⟨_,compact_chart_mem x hkn,(ae_restrict_iff' hm).mp
    (compact_chart_ae hp x hk hkt h.1.measurableSet ?_)⟩
  filter_upwards [hn',ae_restrict_mem hk.measurableSet] with y hy hyk
  intro ha
  have h' : e.symm y ∈ A ∩ U := ⟨ha,(hb (ht hyk)).2⟩
  rw [he] at h'
  exact hy (h'.2 i)

theorem analytic_ae_compl (hp : IsKahler p) (h : IsAnalyticSubvariety V A)
    (hd : Dense Aᶜ) : ∀ᵐ x ∂μ(hp), x ∉ A := by
  choose W hw ha using local_analytic_ae hp h hd
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ interior (W x))
    (fun _ ↦ isOpen_interior) (fun x _ ↦ mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hw x)⟩)
  filter_upwards [ae_all_iff.mpr (fun x : ↥s ↦ ha x.val)] with y hy
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hs (mem_univ y))
  obtain ⟨hxs,hxy⟩ := mem_iUnion.mp hx
  exact hy ⟨x,hxs⟩ (interior_subset hxy)

end KAWA.CT
