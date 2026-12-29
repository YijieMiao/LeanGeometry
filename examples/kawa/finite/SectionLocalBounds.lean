module

public import PotentialBounds
public import LeanGeometry.KahlerRicciFlow.TerminalJets
import all RealSecond
import all LogBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Local bounds for the logarithmic volume ratio

Localize the coordinate estimate from Theorem 3.6 using the interior balls of
Theorem 3.11. The constants can depend on a compact subset of the comparison
region. Neither the comparison nor the estimates extend across its boundary.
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

private theorem local_coordinate_metric_bound (hb : IsKahler b)
    {T N : ℝ} (hT : 0 < T) (hN : 0 < N) {W : Set X} (hW : IsOpen W) (e : Chart n X)
    {K : Set V} (hk : IsCompact K) (hs : K ⊆ e.val.target)
    (hsW : ∀ z ∈ K, e.val.symm z ∈ W) (j : ℕ) :
    ∃ C : ℝ, ∀ w : ℝ → ↥(closedForms n X), IsKahlerRicciFlow b w T →
      (∀ t ∈ Ico 0 T, ∀ (i : Chart n X) z, z ∈ i.val.target → i.val.symm z ∈ W → ∀ v : V,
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
      (∀ t ∈ Ico 0 T, ∀ (i : Chart n X) z, z ∈ i.val.target → i.val.symm z ∈ W → ∀ v : V,
        N⁻¹ * b.val i z ![v,I • v] ≤ (w t).val i z ![v,I • v] ∧
        (w t).val i z ![v,I • v] ≤ N * b.val i z ![v,I • v]) →
      ∀ t ∈ Ico 0 T, ∀ z ∈ O, ‖iteratedFDeriv ℝ j (metricMatrix (w t) e) z‖ ≤ M := by
    let o := L.symm p.val
    let s := e.val.target ∩ e.val.symm ⁻¹' W
    have hs' : IsOpen s := e.val.symm.continuousOn.isOpen_inter_preimage e.val.open_target hW
    have ho : L o ∈ s := by
      rw [show L o = p.val from L.apply_symm_apply _]
      exact ⟨hs p.property, hsW _ p.property⟩
    have hmem := L.continuous.continuousAt.preimage_mem_nhds (hs'.mem_nhds ho)
    obtain ⟨R,hR,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hmem
    obtain ⟨r,hr,hrR⟩ := exists_between hR
    obtain ⟨_,h⟩ := OpenDomain.chart_spatial_jets_of_comparison j
      ((OpenDomain.isKahler_iff b).mpr hb) hW e L o hrR (fun _ hz ↦ (hball hz).1)
      (fun _ hz ↦ (hball hz).2) hN
    obtain ⟨C,hC⟩ := h b ((OpenDomain.isKahler_iff b).mpr hb)
    refine ⟨L.symm ⁻¹' Metric.ball o r, Metric.isOpen_ball.preimage L.symm.continuous,
      Metric.mem_ball_self hr,C * ‖L.symm.toContinuousLinearMap‖ ^ j,?_⟩
    intro w hw hcmp t ht z hz
    have hτ := (OpenDomain.flow_iff b w _).mpr ((isKahlerRicciFlowOn_ofReal_iff hT).mpr hw)
    have hB := (hC _ w hτ (fun s hs hs' i y hy hz ↦ hcmp s
      ⟨hs,(ENNReal.ofReal_lt_ofReal_iff hT).mp hs'⟩ i y hy hz)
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

private theorem local_coordinate_log_bound (hb : IsKahler b)
    {T N : ℝ} (hT : 0 < T) (hN : 0 < N) {W : Set X} (hW : IsOpen W) (Ω : PositiveVolume n X) (e : Chart n X)
    {K : Set V} (hk : IsCompact K) (hs : K ⊆ e.val.target)
    (hsW : ∀ z ∈ K, e.val.symm z ∈ W) (j : ℕ) :
    ∃ C : ℝ, ∀ w : ℝ → ↥(closedForms n X), IsKahlerRicciFlow b w T →
      (∀ t ∈ Ico 0 T, ∀ (i : Chart n X) z, z ∈ i.val.target → i.val.symm z ∈ W → ∀ v : V,
        N⁻¹ * b.val i z ![v,I • v] ≤ (w t).val i z ![v,I • v] ∧
        (w t).val i z ![v,I • v] ≤ N * b.val i z ![v,I • v]) →
      ∀ t ∈ Ico 0 T, ∀ z ∈ K, ‖iteratedFDeriv ℝ j (kahlerLog (w t) Ω ∘ e.val.symm) z‖ ≤ C := by
  choose C hC using fun i : ℕ ↦ local_coordinate_metric_bound hb hT hN hW e hk hs hsW i
  let D := max 1 (∑ i ∈ Finset.range (j+1), |C i|)
  let U : Set Mat := {A | 0 < A.det.re}
  let F := fun A : Mat ↦ Real.log ((n.factorial : ℝ) * A.det.re)
  have hU : IsOpen U := isOpen_lt continuous_const (real_det_smooth (n := n)).continuous
  have hF : ContDiffOn ℝ ∞ F U := by
    apply hU.contDiffOn_iff.mpr
    intro A hA
    exact (contDiffAt_const.mul (real_det_smooth (n := n)).contDiffAt).log
      (mul_pos (factorial_pos_real n) hA).ne'
  obtain ⟨B,_,hB⟩ := exists_metric_inverse_bound hb e hk hs hN
  obtain ⟨L,hL,hp,hkL⟩ := log_metric_compact (n := n) B
  obtain ⟨A,hA⟩ := smooth_jet_bound hU hL (fun _ ha ↦ hp _ ha) hF j
  have hΩ : ContDiffOn ℝ ∞ (Real.log ∘ Ω.density e) e.val.target :=
    e.val.open_target.contDiffOn_iff.mpr (fun _ hz ↦ volume_log_smooth Ω e hz)
  obtain ⟨R,hR⟩ := smooth_jet_bound e.val.open_target hk hs hΩ j
  refine ⟨j.factorial * A * D ^ j + R,?_⟩
  intro w hw hc t ht z hz
  have ht' := hw.2.2.choose t ht
  let g := metricMatrix (w t) e
  have hg : ContDiffOn ℝ ∞ g e.val.target :=
    e.val.open_target.contDiffOn_iff.mpr (fun _ hy ↦ metricMatrix_smooth (w t) e hy)
  have hmap : MapsTo g e.val.target U := fun _ hy ↦ metricMatrix_det_pos ht' e hy
  have hmem : g z ∈ L := by
    obtain ⟨h₁,h₂⟩ := hB _ ht' z hz (hc t ht e z (hs hz) (hsW _ hz))
    exact hkL _ (metricMatrix_posDef ht' e (hs hz)) h₁ h₂
  have hD (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i g e.val.target z‖ ≤ D ^ i := by
    rw [iteratedFDerivWithin_of_isOpen _ e.val.open_target (hs hz)]
    refine ((hC i w hw hc t ht z hz).trans (le_abs_self _)).trans ?_
    exact ((Finset.single_le_sum (f := fun a ↦ |C a|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hij))).trans (le_max_right _ _)).trans
        (le_self_pow₀ (le_max_left _ _) (Nat.ne_of_gt hi))
  have hl := norm_iteratedFDerivWithin_comp_le hF hg (n := j) (by simp)
    hU.uniqueDiffOn e.val.open_target.uniqueDiffOn hmap (hs hz)
    (fun i hi ↦ hA i hi _ hmem) hD
  have hr := hR j le_rfl z hz
  rw [iteratedFDerivWithin_of_isOpen _ e.val.open_target (hs hz)] at hl hr
  have he : kahlerLog (w t) Ω ∘ e.val.symm =ᶠ[𝓝 z] (F ∘ g) - (Real.log ∘ Ω.density e) := by
    filter_upwards [e.val.open_target.mem_nhds (hs hz)] with y hy
    rw [Function.comp_apply,kahlerLog_chart ht' Ω e hy,Real.log_div
      (mul_pos (factorial_pos_real n) (metricMatrix_det_pos ht' e hy)).ne'
      (Ω.positive e y hy).ne']
    rfl
  have hl' := e.val.open_target.contDiffOn_iff.mp (hF.comp hg hmap) (hs hz)
  rw [(he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds,iteratedFDeriv_sub_apply (i := j) (hl'.of_le (by simp))
    ((volume_log_smooth Ω e (hs hz)).of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add hl hr)


variable {w : ℝ → ↥(closedForms n X)} {T : ℝ}

open TopologicalSpace

/-- Uniform estimates for every spatial derivative of the potential speed
on a compact chart subset of an open region of metric comparison. -/
theorem log_coordinate_bound_on_open (hb : IsKahler b) (hw : IsKahlerRicciFlow b w T)
    (hT : 0 < T) (U : Opens X) (hc : ∀ K : Set X, IsCompact K → K ⊆ U → ∃ A : ℝ, 0 < A ∧
      ∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ K → ∀ v : V,
        A⁻¹ * b.val e z ![v,I • v] ≤ (w t).val e z ![v,I • v] ∧
        (w t).val e z ![v,I • v] ≤ A * b.val e z ![v,I • v])
    (Ω : PositiveVolume n X) (e : Chart n X)
    {K : Set V} (hk : IsCompact K) (hs : K ⊆ e.val.target)
    (hsU : ∀ z ∈ K, e.val.symm z ∈ U) (j : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Ico 0 T, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ j (kahlerLog (w t) Ω ∘ e.val.symm) z‖ ≤ C := by
  have hm := hk.image_of_continuousOn (e.val.symm.continuousOn.mono hs)
  obtain ⟨L,hL,hi,hLU⟩ := exists_compact_between hm U.isOpen (image_subset_iff.mpr fun z hz ↦ hsU z hz)
  obtain ⟨A,hA,hcA⟩ := hc L hL hLU
  obtain ⟨C,hC⟩ := local_coordinate_log_bound hb hT hA isOpen_interior Ω e hk hs
    (fun z hz ↦ hi (mem_image_of_mem _ hz)) j
  exact ⟨C,hC w hw (fun t ht i z hz hu ↦ hcA t ht i z hz (interior_subset hu))⟩
