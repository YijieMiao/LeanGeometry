module

public import RealSecond
public import OpenLowerFieldsComparison
import all OpenLowerFieldsComparison
import all OpenMetricClock

/-!
# Conditional globalization of real second derivatives

Tosatti, KAWA, Theorem 3.11, p. 23. The local Hessian is an explicit
premise of the conversion theorem. The bounds on the two lower jets follow
from local comparison. The finite covering argument keeps the delayed
cost independent of the initial form and all costs independent of the
lifespan, including infinite lifespans.
-/

public section
noncomputable section
namespace KAWA.OpenDomain
open Matrix Complex Set Filter KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder NNReal ENNReal Topology

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1800000

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Grad" => SourceLinearMap EU Mat
local notation "Hess" => SourceLinearMap EU Grad

variable [SigmaCompactSpace X]

private theorem intrinsic_second_local (hb : IsKahler b) {U : Set X} (hu : IsOpen U)
    {N : ℝ} (hN : 0 < N) (L : EU ≃L[ℝ] V)
    (hcoord : ∀ (e : Chart n X) (o : EU) {r R : ℝ}, 0 < r → r < R →
      MapsTo L (Metric.closedBall o R) e.val.target →
      (∀ y ∈ Metric.closedBall o R, e.val.symm (L y) ∈ U) →
      ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x ∈ Metric.closedBall o r,
        ‖(show Hess from fderiv ℝ (fderiv ℝ (metricMatrix (w t) e ∘ L)) x)‖ ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t →
          ‖(show Hess from fderiv ℝ (fderiv ℝ (metricMatrix (w t) e ∘ L)) x)‖ ≤ C ε))
    {p : X} (hp : p ∈ U) :
    ∃ K : Set X, IsOpen K ∧ p ∈ K ∧
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x ∈ K,
        intrinsicSize b (w t) 2 x ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → intrinsicSize b (w t) 2 x ≤ C ε) := by
  let e : Chart n X := ⟨chartAt V p,chart_mem_atlas _ _⟩
  have he : p ∈ e.val.source := mem_chart_source _ _
  let o := L.symm (e.val p)
  have he' : L o = e.val p := L.apply_symm_apply _
  have ht : L o ∈ e.val.target := he' ▸ e.val.map_source he
  have hi : e.val.symm (L o) ∈ U := by rwa [he',e.val.left_inv he]
  have hmem : L ⁻¹' (e.val.target ∩ e.val.symm ⁻¹' U) ∈ 𝓝 o :=
    L.continuous.continuousAt.preimage_mem_nhds (inter_mem (e.val.open_target.mem_nhds ht)
      ((e.val.continuousAt_symm ht).preimage_mem_nhds (hu.mem_nhds hi)))
  obtain ⟨R,hR,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hmem
  obtain ⟨r,hr,hrR⟩ := exists_between hR
  have h₁ : MapsTo L (Metric.closedBall o R) e.val.target := fun _ hz => (hball hz).1
  have h₂ : ∀ y ∈ Metric.closedBall o R, e.val.symm (L y) ∈ U := fun _ hz => (hball hz).2
  have h₃ : MapsTo L (Metric.closedBall o r) e.val.target :=
    h₁.mono_left (Metric.closedBall_subset_closedBall hrR.le)
  have hk := (isCompact_closedBall o r).image L.continuous
  have hin : ∀ z ∈ L '' Metric.closedBall o r, e.val.symm z ∈ U := by
    rintro _ ⟨y,hy,rfl⟩
    exact h₂ _ (Metric.closedBall_subset_closedBall hrR.le hy)
  let K := e.val.source ∩ (L.symm ∘ e.val) ⁻¹' Metric.ball o r
  have hK : K ∈ 𝓝 p := inter_mem (e.val.open_source.mem_nhds he)
    ((L.symm.continuous.continuousAt.comp (e.val.continuousAt he)).preimage_mem_nhds
      (Metric.ball_mem_nhds o hr))
  obtain ⟨A,_,hA⟩ := exists_metric_inverse_bound hb e hk h₃.image_subset hN
  obtain ⟨P,hP⟩ := chart_derivative_bound_of_comparison hb hu e hk h₃.image_subset hin hN
  choose J hJ using spatial_bound e L
  obtain ⟨D,_,hD⟩ := intrinsic_second_on_ball hb e L o h₃
  obtain ⟨C,hC⟩ := hcoord e o hr hrR h₁ h₂
  let M := fun q => max A ((J q) : ℝ)
  refine ⟨interior K,isOpen_interior,mem_interior_iff_mem_nhds.mpr hK,
    fun ε => D * (C ε + M (P ε)),?_⟩
  intro w₀ hw₀
  obtain ⟨P₀,hP₀⟩ := hP w₀ hw₀
  obtain ⟨C₀,hC₀⟩ := hC w₀ hw₀
  refine ⟨D * (C₀ + M P₀),?_⟩
  intro τ w hw hc t ht₀ htτ x hx
  have hx' : x ∈ K := interior_subset hx
  let y := L.symm (e.val x)
  have hy : y ∈ Metric.closedBall o r := Metric.ball_subset_closedBall hx'.2
  have hxy : e.val.symm (L y) = x := by rw [show L y = e.val x from L.apply_symm_apply _,e.val.left_inv hx'.1]
  have hm := mem_image_of_mem L hy
  have hbnd := (hA (w t) (flow_slice hw ht₀ htτ) _ hm
    (hc t ht₀ htτ e _ (h₃ hy) (hin _ hm))).1
  obtain ⟨hp₀,hpε⟩ := hP₀ τ w hw hc t ht₀ htτ _ hm
  obtain ⟨hc₀,hcε⟩ := hC₀ τ w hw hc t ht₀ htτ y hy
  rw [← hxy]
  exact ⟨hD _ _ hy _ _ (hbnd.trans (le_max_left _ _))
    ((hJ P₀ _ _ (h₃ hy) hp₀).trans (le_max_right _ _)) hc₀,fun ε he ht =>
    hD _ _ hy _ _ (hbnd.trans (le_max_left _ _))
      ((hJ _ _ _ (h₃ hy) (hpε ε he ht)).trans (le_max_right _ _)) (hcε ε he ht)⟩

/-- A local Euclidean Hessian estimate implies a uniform order-two
intrinsic bound on every compact subset of the comparison region. The
coordinate hypothesis concerns only the Hessian. The two lower orders
are supplied by the local first-derivative and metric comparisons. -/
theorem intrinsic_second_of_coordinate_hessian (hb : IsKahler b)
    {U K : Set X} (hu : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    {N : ℝ} (hN : 0 < N) (L : EU ≃L[ℝ] V)
    (hcoord : ∀ (e : Chart n X) (o : EU) {r R : ℝ}, 0 < r → r < R →
      MapsTo L (Metric.closedBall o R) e.val.target →
      (∀ y ∈ Metric.closedBall o R, e.val.symm (L y) ∈ U) →
      ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x ∈ Metric.closedBall o r,
        ‖(show Hess from fderiv ℝ (fderiv ℝ (metricMatrix (w t) e ∘ L)) x)‖ ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t →
          ‖(show Hess from fderiv ℝ (fderiv ℝ (metricMatrix (w t) e ∘ L)) x)‖ ≤ C ε)) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x ∈ K,
        intrinsicSize b (w t) 2 x ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → intrinsicSize b (w t) 2 x ≤ C ε) := by
  classical
  choose W hW using fun p : ↥K => intrinsic_second_local hb hu hN L hcoord (hku p.property)
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover W (fun i => (hW i).1)
    (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,(hW _).2.1⟩)
  choose C hC using fun p => (hW p).2.2
  refine ⟨fun ε => ∑ i ∈ s, |C i ε|,?_⟩
  intro w₀ hw₀
  choose M hM using fun i => hC i w₀ hw₀
  refine ⟨∑ i ∈ s, |M i|,?_⟩
  intro τ w hw hc t ht ht' x hx
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hs hx)
  obtain ⟨h₀,hε⟩ := hM i τ w hw hc t ht ht' x hx'
  have hsum (f : ↥K → ℝ) : f i ≤ ∑ j ∈ s, |f j| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) hi)
  exact ⟨h₀.trans (hsum M),fun ε hp h => (hε ε hp h).trans (hsum fun j => C j ε)⟩

end KAWA.OpenDomain
