module

public import FlowApplication
import all RealSecond

/-!
# Coordinate derivative estimates of the metric in the time gap

On each compact part of a single chart, apply the estimates that lead
to KAWA (3.29), in the finite time-gap setting of Theorem 3.6. Transfer
back from real Euclidean balls before choosing a common upper bound.
-/

public section
noncomputable section
namespace KAWA
open Complex Matrix Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder Topology ENNReal

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1400000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

theorem metric_coordinate_bound_of_comparison (hb : IsKahler b)
    {T N : ℝ} (hT : 0 < T) (hN : 0 < N) (e : Chart n X)
    {K : Set V} (hk : IsCompact K) (hs : K ⊆ e.val.target) (j : ℕ) :
    ∃ C : ℝ, ∀ w : ℝ → ↥(closedForms n X), IsKahlerRicciFlow b w T →
      (∀ t ∈ Ico 0 T, ∀ (i : Chart n X) z, z ∈ i.val.target → ∀ v : V,
        N⁻¹ * b.val i z ![v,I • v] ≤ (w t).val i z ![v,I • v] ∧
        (w t).val i z ![v,I • v] ≤ N * b.val i z ![v,I • v]) →
      ∀ t ∈ Ico 0 T, ∀ z ∈ K, ‖iteratedFDeriv ℝ j (metricMatrix (w t) e) z‖ ≤ C := by
  by_cases hn : n = 0
  · subst n
    refine ⟨0,?_⟩
    intro w _ _ t _ z _
    have h : iteratedFDeriv ℝ j (metricMatrix (w t) e) z = 0 := by
      ext a i
      exact Fin.elim0 i
    rw [h,norm_zero]
  obtain ⟨m,hm,⟨L⟩⟩ := exists_real_coordinates n hn
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have near (p : ↥K) :
      ∃ O : Set V, IsOpen O ∧ p.val ∈ O ∧ ∃ M : ℝ,
      ∀ w : ℝ → ↥(closedForms n X), IsKahlerRicciFlow b w T →
      (∀ t ∈ Ico 0 T, ∀ (i : Chart n X) z, z ∈ i.val.target → ∀ v : V,
        N⁻¹ * b.val i z ![v,I • v] ≤ (w t).val i z ![v,I • v] ∧
        (w t).val i z ![v,I • v] ≤ N * b.val i z ![v,I • v]) →
      ∀ t ∈ Ico 0 T, ∀ z ∈ O, ‖iteratedFDeriv ℝ j (metricMatrix (w t) e) z‖ ≤ M := by
    let o := L.symm p.val
    have ho : L o ∈ e.val.target := by rw [show L o = p.val from L.apply_symm_apply _]; exact hs p.property
    have hmem := L.continuous.continuousAt.preimage_mem_nhds (e.val.open_target.mem_nhds ho)
    obtain ⟨R,hR,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hmem
    obtain ⟨r,hr,hrR⟩ := exists_between hR
    obtain ⟨_,h⟩ := OpenDomain.chart_spatial_jets_of_comparison j
      ((OpenDomain.isKahler_iff b).mpr hb) isOpen_univ e L o hrR hball
      (fun _ _ ↦ mem_univ _) hN
    obtain ⟨C,hC⟩ := h b ((OpenDomain.isKahler_iff b).mpr hb)
    refine ⟨L.symm ⁻¹' Metric.ball o r, Metric.isOpen_ball.preimage L.symm.continuous,
      Metric.mem_ball_self hr,C * ‖L.symm.toContinuousLinearMap‖ ^ j,?_⟩
    intro w hw hcmp t ht z hz
    have hτ := (OpenDomain.flow_iff b w _).mpr ((isKahlerRicciFlowOn_ofReal_iff hT).mpr hw)
    have hB := (hC _ w hτ (fun s hs hs' i y hy _ ↦ hcmp s
      ⟨hs,(ENNReal.ofReal_lt_ofReal_iff hT).mp hs'⟩ i y hy)
      t ht.1 ((ENNReal.ofReal_lt_ofReal_iff hT).mpr ht.2)
      (L.symm z) (Metric.ball_subset_closedBall hz) j le_rfl).1
    have htr := OpenDomain.real_jet_transfer L (metricMatrix (w t) e) (L.symm z) j
    rw [L.apply_symm_apply] at htr
    exact htr.trans (mul_le_mul_of_nonneg_right hB (by positivity))
  choose O hO ho C hC using near
  obtain ⟨s,hcover⟩ := hk.elim_finite_subcover O hO
    (fun z hz ↦ mem_iUnion.mpr ⟨⟨z,hz⟩,ho _⟩)
  refine ⟨∑ i ∈ s, |C i|,?_⟩
  intro w hw hcmp t ht z hz
  obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp (hcover hz)
  exact ((hC i w hw hcmp t ht z hz').trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun a ↦ |C a|) (fun _ _ ↦ abs_nonneg _) hi)

theorem initial_metric_coordinate_bound (hb : IsKahler b) (hpos : 0 < flowTime b)
    (hgap : flowTime b < classTime n X b (firstChernClass b hb)) (e : Chart n X)
    {K : Set V} (hk : IsCompact K) (hs : K ⊆ e.val.target) (j : ℕ) :
    let T := (flowTime b).toReal
    ∃ C : ℝ, ∀ w : ℝ → ↥(closedForms n X), IsKahlerRicciFlow b w T →
      ∀ t ∈ Ico 0 T, ∀ z ∈ K, ‖iteratedFDeriv ℝ j (metricMatrix (w t) e) z‖ ≤ C := by
  intro T
  obtain ⟨N,hN,hcmp⟩ := initial_metric_equivalence hb hpos hgap
  have hT : 0 < T := ENNReal.toReal_pos hpos.ne' (ne_top_of_lt hgap)
  obtain ⟨C,hC⟩ := metric_coordinate_bound_of_comparison hb hT hN e hk hs j
  exact ⟨C,fun w hw ↦ hC w hw (hcmp w hw)⟩

end KAWA
