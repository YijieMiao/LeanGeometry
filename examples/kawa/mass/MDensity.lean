module

public import MPotential
public import MTracePotential

/-! # The local and global scalar potentials use the same test densities -/

public section
noncomputable section
namespace KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

open scoped Distributions
open KAWA.CT IsManifold
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Multilinear.Coordinates
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "ν" => modelHaar («E» := E)

/-- A compactly supported scalar test pushed into a single chart and
extended smoothly by zero, with the correct reference volume. -/
@[expose] def pushTest (hp : IsKahler p) (e : Chart n X) (φ : 𝓓(domain e, ℝ)) : FunR := by
  let ψ := normalize hp e φ
  refine ⟨e.val.source.indicator (fun x ↦ ψ (e.val x)), ?_⟩
  let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
  intro x
  by_cases hx : x ∈ e.val.source
  · have he := subset_maximalAtlas (I := 𝓘(ℝ, V)) (n := ∞) e.property
    have hd := contMDiffAt_iff_contDiffAt.mpr (ψ.contDiff.contDiffAt (x := e.val x))
    apply (hd.comp x (contMDiffAt_of_mem_maximalAtlas he hx)).congr_of_eventuallyEq
    exact (e.val.open_source.eventually_mem hx).mono fun _ hy ↦ indicator_of_mem hy _
  · have hs : tsupport ψ ⊆ e.val.target := ψ.tsupport_subset
    have hc : IsClosed (e.val.symm '' tsupport ψ) :=
      (ψ.hasCompactSupport.image_of_continuousOn (e.val.continuousOn_symm.mono hs)).isClosed
    have hn : x ∉ e.val.symm '' tsupport ψ := by
      rintro ⟨z, hz, rfl⟩
      exact hx (e.val.map_target (hs hz))
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hc.isOpen_compl.mem_nhds hn] with y hy
    by_cases h : y ∈ e.val.source
    · have hm : e.val y ∉ tsupport ψ := fun hz ↦ hy ⟨_, hz, e.val.left_inv h⟩
      rw [indicator_of_mem h, image_eq_zero_of_notMem_tsupport hm]
    · exact indicator_of_notMem h _

theorem pushTest_apply (hp : IsKahler p) (e : Chart n X) (φ : 𝓓(domain e, ℝ))
    {x : X} (hx : x ∈ e.val.source) :
    pushTest hp e φ x = normalize hp e φ (e.val x) :=
  indicator_of_mem hx (fun y ↦ normalize hp e φ (e.val y))

theorem pushTest_zero (hp : IsKahler p) (e : Chart n X) (φ : 𝓓(domain e, ℝ))
    {x : X} (hx : x ∉ e.val.source) :
    pushTest hp e φ x = 0 :=
  indicator_of_notMem hx (fun y ↦ normalize hp e φ (e.val y))

theorem pushTest_density (hp : IsKahler p) (a : X) (φ : 𝓓(domain (achart V a), ℝ)) :
    smoothDensity hp (pushTest hp (achart V a) φ) = localDensity (achart V a) φ := by
  refine LinearMap.ext fun g ↦ ?_
  let e := achart V a
  let F := fun x ↦ g x * pushTest hp e φ x
  let f : V → ℝ := fun z ↦ φ z * g (e.val.symm z)
  let c := (euclideanModelEquiv n).symm
  have hc : MeasurableEmbedding c := c.toHomeomorph.measurableEmbedding
  have hs := measurableSet_extChartAt_target (I := J) a
  have h := chart_integral_density_mul (F := F) hp a hs Subset.rfl
    (g.contMDiff.continuous.mul (pushTest hp e φ).contMDiff.continuous)
  rw [PartialEquiv.symm_image_target_eq_source, extChartAt_source] at h
  have hzero : ∀ x ∉ (chartAt V a).source, F x = 0 :=
    fun _ hx ↦ mul_eq_zero_of_right _ (pushTest_zero hp e φ hx)
  change (∫ x, F x ∂μ(hp)) = ∫ z, f z ∂Measure.map c ν
  rw [hc.integral_map, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, h]
  have hout : ∀ z ∉ (extChartAt J a).target, f (c z) = 0 := by
    intro z hz
    have ht : c z ∉ tsupport φ := by
      intro hu
      apply hz
      rw [extChartAt_target]
      exact ⟨φ.tsupport_subset hu, c.symm.surjective z⟩
    simp only [f, image_eq_zero_of_notMem_tsupport ht, zero_mul]
  refine (setIntegral_congr_fun hs ?_).trans (setIntegral_eq_integral_of_forall_compl_eq_zero hout)
  intro z hz
  have ht : c z ∈ e.val.target := by
    rw [extChartAt_target] at hz
    exact hz.1
  dsimp only
  rw [chartDensity_eq_modelFactor_mul hp a hz]
  change (modelFactor n * (metricMatrix p e (c z)).det.re) *
    (g (e.val.symm (c z)) * pushTest hp e φ (e.val.symm (c z))) =
    φ (c z) * g (e.val.symm (c z))
  rw [pushTest_apply hp e φ (e.val.map_target ht), e.val.right_inv ht, normalize_apply,
    mul_comm (g _), ← mul_assoc, mul_comm (φ _), ← mul_assoc, mul_inv_cancel₀
      (mul_pos (modelFactor_pos n) (metricMatrix_det_pos hp e ht)).ne', one_mul]

/-- The same global scalar functional gives the correction for every
coordinate coefficient, including those with different chart densities. -/
theorem chartCurrent_global_potential (hp : IsKahler p) (α : ↥(closedForms n X))
    (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ action hp α u L)
    (a : X) (φ : 𝓓(domain (achart V a), ℝ)) (v w : V) :
    (chartCurrent hp (achart V a) (action hp α u) hT).act φ ![v,w] =
      (∫ z, φ z * α.val (achart V a) z ![v,w] ∂coordHaar n) +
        potential hp u (pushTest hp (achart V a) (leviTest φ v w)) := by
  rw [chartCurrent_potential, potential_apply, pushTest_density]
  rfl

end KAWA.Mass
