module

public import RealSecondDimension
import all RealSecond

/-!
# From real coordinate derivatives to arbitrary intrinsic order

Conditional conversion for Tosatti, KAWA, Theorem 3.11, p. 23.
All local coordinate derivative estimates through the prescribed order
remain explicit inputs. The chart constant includes the operator norm
of the inverse real coordinate equivalence. A finite subcover keeps the
delayed constant independent of the initial metric and of the lifespan.
-/

public section
noncomputable section
namespace KAWA.OpenDomain
open Matrix Complex Set Filter RealChart
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder NNReal ENNReal Topology

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι

/-- A single chart bound for both background tensor norms through any
given order, uniform over forms and points. Every coordinate derivative
is measured in the same real Euclidean coordinates. -/
theorem intrinsic_higher_on_ball (k : ℕ) (hb : IsKahler b) (e : Chart n X)
    (L : EU ≃L[ℝ] V) (o : EU) {r : ℝ} (hs : MapsTo L (Metric.closedBall o r) e.val.target) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w : ↥(closedForms n X), ∀ x ∈ Metric.closedBall o r,
      ∀ B : ℝ, (∀ j ≤ k, ‖iteratedFDeriv ℝ j (metricMatrix w e ∘ L) x‖ ≤ B) →
      intrinsicSize b w k (e.val.symm (L x)) ≤ D * B := by
  have hk := (isCompact_closedBall o r).image L.continuous
  obtain ⟨C,hC,h⟩ := exists_kahler_chart_bound e.val.open_target hk hs.image_subset b e
    Subset.rfl (fun z hz => hb e z hz) k
  refine ⟨C * (max 1 ‖L.symm.toContinuousLinearMap‖)^k,by positivity,?_⟩
  intro w x hx B hB
  rw [intrinsicSize_eq hb w k e (e.val.map_target (hs hx)),e.val.right_inv (hs hx),mul_assoc]
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le k))
  refine h w (L x) (mem_image_of_mem _ hx) _ (by positivity) ?_
  intro j hj
  rw [mul_comm]
  exact (real_jet_transfer L (metricMatrix w e) x j).trans
    (mul_le_mul (hB j hj) ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) j).trans
      (pow_le_pow_right₀ (le_max_left _ _) hj)) (by positivity) hB₀)

private theorem intrinsic_higher_local (k : ℕ) (hb : IsKahler b) {U : Set X} (hu : IsOpen U)
    {N : ℝ} (L : EU ≃L[ℝ] V)
    (hcoord : ∀ (e : Chart n X) (o : EU) {r R : ℝ}, 0 < r → r < R →
      MapsTo L (Metric.closedBall o R) e.val.target →
      (∀ y ∈ Metric.closedBall o R, e.val.symm (L y) ∈ U) →
      ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x ∈ Metric.closedBall o r, ∀ j ≤ k,
        ‖iteratedFDeriv ℝ j (metricMatrix (w t) e ∘ L) x‖ ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t →
          ‖iteratedFDeriv ℝ j (metricMatrix (w t) e ∘ L) x‖ ≤ C ε))
    {p : X} (hp : p ∈ U) :
    ∃ K : Set X, IsOpen K ∧ p ∈ K ∧
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x ∈ K,
        intrinsicSize b (w t) k x ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → intrinsicSize b (w t) k x ≤ C ε) := by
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
  let K := e.val.source ∩ (L.symm ∘ e.val) ⁻¹' Metric.ball o r
  have hK : K ∈ 𝓝 p := inter_mem (e.val.open_source.mem_nhds he)
    ((L.symm.continuous.continuousAt.comp (e.val.continuousAt he)).preimage_mem_nhds
      (Metric.ball_mem_nhds o hr))
  obtain ⟨D,_,hD⟩ := intrinsic_higher_on_ball k hb e L o h₃
  obtain ⟨C,hC⟩ := hcoord e o hr hrR h₁ h₂
  refine ⟨interior K,isOpen_interior,mem_interior_iff_mem_nhds.mpr hK,fun ε => D * C ε,?_⟩
  intro w₀ hw₀
  obtain ⟨C₀,hC₀⟩ := hC w₀ hw₀
  refine ⟨D * C₀,?_⟩
  intro τ w hw hc t ht₀ htτ x hx
  have hx' : x ∈ K := interior_subset hx
  let y := L.symm (e.val x)
  have hy : y ∈ Metric.closedBall o r := Metric.ball_subset_closedBall hx'.2
  have hxy : e.val.symm (L y) = x := by
    rw [show L y = e.val x from L.apply_symm_apply _,e.val.left_inv hx'.1]
  have h := hC₀ τ w hw hc t ht₀ htτ y hy
  rw [← hxy]
  exact ⟨hD _ y hy C₀ (fun j hj => (h j hj).1),
    fun ε he ht => hD _ y hy _ (fun j hj => (h j hj).2 ε he ht)⟩

/-- Uniform bounds on all real coordinate derivatives through order k
give the compact-uniform intrinsic bound, with the delayed constant
selected before the initial Kähler form. -/
theorem intrinsic_higher_of_coordinate_jets (k : ℕ) (hb : IsKahler b)
    {U K : Set X} (hu : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    {N : ℝ} (_hN : 0 < N) (L : EU ≃L[ℝ] V)
    (hcoord : ∀ (e : Chart n X) (o : EU) {r R : ℝ}, 0 < r → r < R →
      MapsTo L (Metric.closedBall o R) e.val.target →
      (∀ y ∈ Metric.closedBall o R, e.val.symm (L y) ∈ U) →
      ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x ∈ Metric.closedBall o r, ∀ j ≤ k,
        ‖iteratedFDeriv ℝ j (metricMatrix (w t) e ∘ L) x‖ ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t →
          ‖iteratedFDeriv ℝ j (metricMatrix (w t) e ∘ L) x‖ ≤ C ε)) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x ∈ K,
        intrinsicSize b (w t) k x ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → intrinsicSize b (w t) k x ≤ C ε) := by
  classical
  choose W hW using fun p : ↥K => intrinsic_higher_local k hb hu L hcoord (hku p.property)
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

/-- A dimension-independent conversion. The coordinate estimate is
needed only in positive complex dimension, with a nonempty real index.
The case of dimension zero uses vanishing of all real tensor components. -/
theorem intrinsic_higher_of_positive_coordinates (k : ℕ) (hb : IsKahler b)
    {U K : Set X} (hu : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    {N : ℝ} (hN : 0 < N)
    (hcoord : n ≠ 0 → ∀ m : ℕ, 0 < m → ∀ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] V)
      (e : Chart n X) (o : EuclideanSpace ℝ (Fin m)) {r R : ℝ}, 0 < r → r < R →
      MapsTo L (Metric.closedBall o R) e.val.target →
      (∀ y ∈ Metric.closedBall o R, e.val.symm (L y) ∈ U) →
      ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x ∈ Metric.closedBall o r, ∀ j ≤ k,
        ‖iteratedFDeriv ℝ j (metricMatrix (w t) e ∘ L) x‖ ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t →
          ‖iteratedFDeriv ℝ j (metricMatrix (w t) e ∘ L) x‖ ≤ C ε)) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x ∈ K,
        intrinsicSize b (w t) k x ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → intrinsicSize b (w t) k x ≤ C ε) := by
  by_cases hn : n = 0
  · subst n
    refine ⟨fun _ => 0,?_⟩
    intro w₀ hw₀
    refine ⟨0,?_⟩
    intro τ w hw hc t ht ht' x hx
    simp [intrinsicSize_zero_dimension]
  · obtain ⟨m,hm,⟨L⟩⟩ := exists_real_coordinates n hn
    exact intrinsic_higher_of_coordinate_jets k hb hu hk hku hN L (hcoord hn m hm L)

end KAWA.OpenDomain
