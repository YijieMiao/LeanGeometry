module

public import JetTransfer
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Ring

/-!
# Uniform Levi estimates on a measuring chart

A compactly supported chart solution is extended by zero. On a fixed
neighborhood of its support use the chart transition estimate. For
pairs at larger distances the uniform bound suffices.
-/

public section
namespace KAWA.Cutoff
open Set Filter
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal ENNReal Matrix.Norms.Elementwise Topology Manifold ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 280000

private theorem extend_control {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {R S K : Set E} {δ : ℝ} (hδ : 0 < δ) (hh : ∀ z ∈ R, ∀ y ∈ K, dist y z ≤ δ → y ∈ S)
    (α : ℝ≥0) :
    ∃ B : ℝ≥0, ∀ t D : ℝ≥0, ∀ v : ParabolicPoint E → F,
      Controlled α D (parabolicCylinder (Icc 0 (t : ℝ)) S) v →
      (∀ p ∈ parabolicCylinder (Icc 0 (t : ℝ)) K, p.space ∉ R → v p = 0) →
      Controlled α (B * D) (parabolicCylinder (Icc 0 (t : ℝ)) K) v := by
  let B : ℝ≥0 := ⟨max 1 (2 / δ ^ (α : ℝ)), by positivity⟩
  have hb : 1 ≤ (B : ℝ) := le_max_left _ _
  refine ⟨B, ?_⟩
  intro t D v hv hz
  let A := parabolicCylinder (Icc 0 (t : ℝ)) K
  let U := parabolicCylinder (Icc 0 (t : ℝ)) S
  have hn (p : ↥A) : ‖v p.val‖ ≤ D := by
    by_cases h : p.val.space ∈ R
    · exact hv.1 p.val ⟨p.property.1, hh _ h _ p.property.2 (by simpa using hδ.le)⟩
    · rw [hz _ p.property h, norm_zero]
      exact D.coe_nonneg
  constructor
  · intro p hp
    exact (hn ⟨p,hp⟩).trans (le_mul_of_one_le_left D.coe_nonneg hb)
  intro p q
  have hd : dist (v p.val) (v q.val) ≤ ((B * D : ℝ≥0) : ℝ) * dist p q ^ (α : ℝ) := by
    by_cases h : dist p q ≤ δ
    · have hdist : dist p q = max (|p.val.time - q.val.time| ^ (1 / 2 : ℝ))
          (dist p.val.space q.val.space) := dist_parabolicPoint _ _ _ _
      have hd' : dist p.val.space q.val.space ≤ δ := (le_max_right _ _).trans (hdist ▸ h)
      by_cases hp : p.val.space ∉ R ∧ q.val.space ∉ R
      · rw [hz _ p.property hp.1, hz _ q.property hp.2, dist_self]
        positivity
      have hboth : p.val.space ∈ S ∧ q.val.space ∈ S := by
        by_cases h0 : p.val.space ∈ R
        · exact ⟨hh _ h0 _ p.property.2 (by simpa using hδ.le),
            hh _ h0 _ q.property.2 (by rwa [dist_comm])⟩
        have h1 : q.val.space ∈ R := Classical.byContradiction (fun h' ↦ hp ⟨h0,h'⟩)
        exact ⟨hh _ h1 _ p.property.2 hd', hh _ h1 _ q.property.2 (by simpa using hδ.le)⟩
      have hlocal := hv.2.dist_le (⟨p.val,p.property.1,hboth.1⟩ : ↥U)
        (⟨q.val,q.property.1,hboth.2⟩ : ↥U)
      exact hlocal.trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left D.coe_nonneg hb) (by positivity))
    have h2 : 2 ≤ (B : ℝ) * dist p q ^ (α : ℝ) :=
      ((div_le_iff₀ (by positivity : 0 < δ ^ (α : ℝ))).mp
        (show 2 / δ ^ (α : ℝ) ≤ (B : ℝ) from le_max_right _ _)).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hδ.le (le_of_not_ge h) α.coe_nonneg) B.coe_nonneg)
    rw [dist_eq_norm, NNReal.coe_mul]
    calc
      _ ≤ (D : ℝ) + D := (norm_sub_le _ _).trans (add_le_add (hn p) (hn q))
      _ = 2 * (D : ℝ) := (two_mul _).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_right h2 D.coe_nonneg).trans_eq (by ring)
  rw [edist_dist, edist_dist]
  have he := ENNReal.ofReal_le_ofReal hd
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg] at he
  exact he

variable {n : ℕ} {ι : Type*} [Fintype ι] {α : ℝ≥0}
local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- A localized heat solution has controlled Levi matrix in any fixed compact
chart region. The constant is uniform in the time length, solution and the
two source bounds, even for pairs that straddle the support boundary. -/
theorem exists_cutoff_global_bound (L : EU ≃L[ℝ] V) (x : EU) (r : ℝ≥0)
    (a e : Chart n X) {K : Set V} (hk : IsCompact K) (he : K ⊆ e.val.target)
    (hm : MapsTo L (Metric.closedBall x (r : ℝ)) a.val.target)
    {χ : EU → ℝ} (hχ : ContDiff ℝ 3 χ) (hs : tsupport χ ⊆ Metric.ball x (r : ℝ))
    (ha : α ≤ 1) :
    ∃ B : ℝ≥0, ∀ t ≤ (1 : ℝ≥0), ∀ C D : ℝ≥0, ∀ u : ℝ → EU → ℝ,
      IsParabolicC2On (cylinder x r t) u →
      eParabolicC2HolderGaugeOn α (cylinder x r t) u ≤ C →
      Controlled α D (cylinder x r t) (lower u) →
      ∀ v : ℝ → X → ℝ,
        (∀ τ ∈ Icc 0 (t : ℝ), ∀ y ∈ a.val.source,
          v τ y = χ (L.symm (a.val y)) * u τ (L.symm (a.val y))) →
        (∀ τ ∈ Icc 0 (t : ℝ), ∀ y ∉ a.val.source, v τ y = 0) →
        Controlled α (B * (C + D)) (parabolicCylinder (Icc 0 (t : ℝ)) K)
          (fun p ↦ chartLevi (v p.time) e p.space) := by
  let A := (a.val.symm ∘ L) '' tsupport χ
  have hkχ : IsCompact (tsupport χ) :=
    (isCompact_closedBall x (r : ℝ)).of_isClosed_subset (isClosed_tsupport χ)
      (hs.trans Metric.ball_subset_closedBall)
  have hA : IsCompact A := hkχ.image_of_continuousOn
    (a.val.continuousOn_symm.comp L.continuous.continuousOn
      (fun _ hy ↦ hm (Metric.ball_subset_closedBall (hs hy))))
  let R := K ∩ e.val.symm ⁻¹' A
  have hR : IsCompact R := hk.of_isClosed_subset
    ((e.val.continuousOn_symm.mono he).preimage_isClosed_of_isClosed hk.isClosed hA.isClosed)
    inter_subset_left
  let W := a.val.source ∩ a.val ⁻¹' (L.symm ⁻¹' Metric.ball x (r : ℝ))
  let U := e.val.target ∩ e.val.symm ⁻¹' W
  have ho : IsOpen U := e.val.isOpen_inter_preimage_symm
    (a.val.isOpen_inter_preimage (Metric.isOpen_ball.preimage L.symm.continuous))
  have hsub : R ⊆ U := by
    rintro z ⟨hz, y, hy, hy'⟩
    refine ⟨he hz, ?_⟩
    change e.val.symm z ∈ W
    rw [← show a.val.symm (L y) = e.val.symm z from hy']
    have ht := hm (Metric.ball_subset_closedBall (hs hy))
    refine ⟨a.val.map_target ht, ?_⟩
    change L.symm (a.val (a.val.symm (L y))) ∈ Metric.ball x (r : ℝ)
    rw [a.val.right_inv ht, L.symm_apply_apply]
    exact hs hy
  obtain ⟨δ,hδ,hδ'⟩ := hR.exists_cthickening_subset_open ho hsub
  let S := K ∩ Metric.cthickening δ R
  have hsk : IsCompact S := hk.inter_right Metric.isClosed_cthickening
  have hbuf : ∀ z ∈ R, ∀ y ∈ K, dist y z ≤ δ → y ∈ S :=
    fun _ hz _ hy hd ↦ ⟨hy, Metric.closedBall_subset_cthickening hz δ hd⟩
  have hs' : ∀ z ∈ S, e.val.symm z ∈ a.val.source := fun _ hz ↦ (hδ' hz.2).2.1
  have hm' : ∀ z ∈ S, L.symm (a.val (e.val.symm z)) ∈ Metric.closedBall x (r : ℝ) :=
    fun _ hz ↦ Metric.ball_subset_closedBall (hδ' hz.2).2.2
  obtain ⟨B,hB⟩ := exists_cutoff_overlap_bound L x r a e hsk (inter_subset_left.trans he)
    hs' hm' hχ ha
  obtain ⟨P,hP⟩ := extend_control (F := M) hδ hbuf α
  refine ⟨P * B, ?_⟩
  intro t ht C D u hu hg hd v hv hv0
  rw [mul_assoc]
  refine hP _ _ _ (hB t ht C D u hu hg hd v hv) ?_
  intro p hp hpr
  have hy : e.val.symm p.space ∉ A := fun h ↦ hpr ⟨hp.2,h⟩
  have hgerm : v p.time ∘ e.val.symm =ᶠ[𝓝 p.space] 0 := by
    filter_upwards [(e.val.continuousAt_symm (he hp.2)).eventually
      (hA.isClosed.isOpen_compl.eventually_mem hy)] with z hz
    change v p.time (e.val.symm z) = 0
    by_cases h : e.val.symm z ∈ a.val.source
    · have hχz : χ (L.symm (a.val (e.val.symm z))) = 0 := by
        apply Function.notMem_support.mp
        intro hn
        apply hz
        refine ⟨_, subset_tsupport χ hn, ?_⟩
        simp only [Function.comp_apply, L.apply_symm_apply, a.val.left_inv h]
      rw [hv _ hp.1 _ h, hχz, zero_mul]
    · exact hv0 _ hp.1 _ h
  unfold chartLevi
  rw [(hgerm.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
  ext i j
  simp [leviMatrix, leviValue]
  rfl

end KAWA.Cutoff
