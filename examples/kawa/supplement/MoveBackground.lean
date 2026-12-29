module

public import UniformGraph
public import RecoverControl
import all RecoverControl
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Spatially displaced smooth coefficients on the closed parabolic cylinder

Derivatives in the parameter are taken inside an open parameter set.
Joint smoothness on a product with a closed time interval is enough.
The time map only has to be a contraction, so it may have a corner.
-/

public section
namespace KAWA.LocalShift
open Set Filter LeanGeometry
open scoped ContDiff Topology NNReal
open DifferentialGeometry.Analysis.Schauder
open KAWA.Cutoff

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set E} {V : Set Y}

/-- Differentiation in the open factor preserves joint smoothness up to
a boundary of the other factor. -/
private theorem partial_smooth_on {F : E × Y → ℝ} (hU : IsOpen U)
    (hV : UniqueDiffOn ℝ V) (hF : ContDiffOn ℝ ∞ F (U ×ˢ V)) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : E × Y ↦
      iteratedFDeriv ℝ k (fun a ↦ F (a,p.2)) p.1) (U ×ˢ V) := by
  induction k with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E ℝ).symm.contDiff.comp_contDiffOn hF
  | succ k ih =>
    let f := fun p : E × Y ↦ iteratedFDeriv ℝ k (fun a ↦ F (a,p.2)) p.1
    let D := U ×ˢ V
    let L := ContinuousLinearMap.inl ℝ E Y
    let g := fun p ↦ (fderivWithin ℝ f D p).comp L
    have hd : ContDiffOn ℝ ∞ g D :=
      (ih.fderivWithin (hU.uniqueDiffOn.prod hV) (m := ∞) (by simp)).clm_comp
        contDiffOn_const
    let T := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) ↦ E) ℝ).symm
    refine (T.contDiff.comp_contDiffOn hd).congr ?_
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have he : HasFDerivAt (fun a ↦ (a,y)) L x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
    have h := (ih.differentiableOn (by simp) (x,y) ⟨hx,hy⟩).hasFDerivWithinAt
    have hm : ∀ᶠ a in 𝓝 x, (a,y) ∈ D := by
      filter_upwards [hU.mem_nhds hx] with a ha
      exact ⟨ha,hy⟩
    have heq : fderiv ℝ (fun a ↦ f (a,y)) x = g (x,y) :=
      (h.comp_hasFDerivAt (g := f) (g' := fderivWithin ℝ f D (x,y))
        (f := fun a ↦ (a,y)) x he hm).fderiv
    exact congrArg T heq

variable {P : Type*} [MetricSpace P] {x : E} {R α : ℝ≥0} {K : Set Y}

private theorem uniform_partial_bounds [FiniteDimensional ℝ E]
    {F : E × Y → ℝ} (hU : IsOpen U) (hV : UniqueDiffOn ℝ V)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ V)) (hK : IsCompact K) (hv : Convex ℝ K)
    (hs : K ⊆ V) (τ : P → Y) (hτ : LipschitzWith 1 τ) (hm : ∀ p, τ p ∈ K)
    {r : ℝ} (hr : Metric.closedBall (0 : E) r ⊆ U) (k : ℕ) :
    ∃ L : ℝ≥0, ∀ a ∈ Metric.closedBall (0 : E) r, ∀ α : ℝ≥0, α ≤ 1 →
      (∀ p, ‖iteratedFDeriv ℝ k (fun b ↦ F (b,τ p)) a‖ ≤ L) ∧
      HolderWith L α (fun p ↦ iteratedFDeriv ℝ k (fun b ↦ F (b,τ p)) a) := by
  let D := Metric.closedBall (0 : E) r ×ˢ K
  let g := fun z : E × Y ↦ iteratedFDeriv ℝ k (fun b ↦ F (b,z.2)) z.1
  have hd : IsCompact D := (isCompact_closedBall _ _).prod hK
  have hcv : Convex ℝ D := (convex_closedBall _ _).prod hv
  have hg : ContDiffOn ℝ 1 g D :=
    ((partial_smooth_on hU hV hF k).mono (prod_mono hr hs)).of_le (by simp)
  obtain ⟨C,hC⟩ := hg.exists_lipschitzOnWith one_ne_zero hcv hd
  obtain ⟨M,hM⟩ := hd.exists_bound_of_continuousOn hg.continuousOn
  let B : ℝ≥0 := ⟨max M 0,le_max_right _ _⟩
  refine ⟨max (2 * B) C, ?_⟩
  intro a ha α hl
  let w := fun p ↦ g (a,τ p)
  have hb (p : P) : ‖w p‖ ≤ B := (hM _ ⟨ha,hm p⟩).trans (le_max_left _ _)
  have hz : HolderWith (2 * B) 0 w := holderWith_zero_of_norm_le hb
  have hL : LipschitzWith C w := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    apply (hC.dist_le_mul (a,τ p) ⟨ha,hm p⟩ (a,τ q) ⟨ha,hm q⟩).trans
    have h : dist (a,τ p) (a,τ q) ≤ dist p q := by
      simpa [Prod.dist_eq] using hτ.dist_le_mul p q
    exact mul_le_mul_of_nonneg_left h C.coe_nonneg
  exact ⟨fun p ↦ (hb p).trans (NNReal.coe_le_coe.mpr
    ((show B ≤ 2 * B by rw [two_mul]; exact le_add_right le_rfl).trans (le_max_left _ _))),
    hz.of_le_of_le hL.holderWith (by positivity) hl⟩

variable [FiniteDimensional ℝ E]

/-- A smooth family over an open parameter set and a possibly closed
second factor gives a map smooth in the entire graph norm after a
Lipschitz change of the second variable. -/
theorem exists_smooth_graph_of_compact
    {F : E × Y → ℝ} (hU : IsOpen U) (hu : (0 : E) ∈ U) (hV : UniqueDiffOn ℝ V)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ V)) (hK : IsCompact K) (hv : Convex ℝ K)
    (hs : K ⊆ V) (τ : P → Y) (hτ : LipschitzWith 1 τ) (hm : ∀ p, τ p ∈ K)
    (hl : α ≤ 1) :
    ∃ g : E → ↥(holderGraph (Prod.fst : P × P → P) Prod.snd
      (fun q ↦ dist q.1 q.2 ^ (α : ℝ))),
      ContDiffAt ℝ ∞ g 0 ∧ ∀ᶠ a in 𝓝 0, ∀ p, (g a).val.1 p = F (a,τ p) := by
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hu)
  let f := fun a p ↦ F (a,τ p)
  let d := fun q : P × P ↦ dist q.1 q.2 ^ (α : ℝ)
  let W := Metric.ball (0 : E) r
  have hw : IsOpen W := Metric.isOpen_ball
  have h0 : (0 : E) ∈ W := Metric.mem_ball_self hr
  have hf (y : E) (hy : y ∈ W) (p : P) : ContDiffAt ℝ ∞ (fun b ↦ f b p) y := by
    have h : ContDiffOn ℝ ∞ (fun b ↦ f b p) U :=
      hF.comp (f := fun b ↦ (b,τ p)) (contDiffOn_id.prodMk contDiffOn_const)
        (fun _ h ↦ ⟨h,hs (hm p)⟩)
    exact h.contDiffAt (hU.mem_nhds (hr' (Metric.ball_subset_closedBall hy)))
  suffices hh : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ W,
      (∀ p, ‖iteratedFDeriv ℝ j (fun z ↦ f z p) y‖ ≤ C) ∧
      (∀ q : P × P, ‖iteratedFDeriv ℝ j
        (fun z ↦ (f z q.1 - f z q.2) / d q) y‖ ≤ C) by
    obtain ⟨g,hg⟩ := holderGraph.exists_smooth_of_uniform_bounds
      (Prod.fst : P × P → P) Prod.snd d hw f hf hh
    refine ⟨g,(hg 0 h0).1,?_⟩
    filter_upwards [hw.mem_nhds h0] with a ha
    exact (hg a ha).2
  intro k
  obtain ⟨L,hL⟩ := uniform_partial_bounds hU hV hF hK hv hs τ hτ hm hr' k
  refine ⟨L,L.coe_nonneg,?_⟩
  intro a ha
  have h := hL a (Metric.ball_subset_closedBall ha) α hl
  refine ⟨h.1,?_⟩
  intro q
  have hc (p : P) : ContDiffAt ℝ k (fun b ↦ f b p) a := (hf a ha p).of_le (by simp)
  exact quotient_bound (hc q.1) (hc q.2) (Real.rpow_nonneg dist_nonneg _) L.coe_nonneg
    (by rw [← dist_eq_norm]; exact h.2.dist_le q.1 q.2)

local notation "J" => Icc (0 : ℝ) 1

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
private theorem cylinder_lip (x : E) (R : ℝ≥0) {τ : ℝ → ℝ} (hτ : LipschitzWith 1 τ) :
    LipschitzWith 1 (fun p : ↥(cylinder x R 1) ↦ (p.val.space,τ p.val.time)) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Prod.dist_eq,NNReal.coe_one,one_mul]
  change max (dist p.val.space q.val.space) (dist (τ p.val.time) (τ q.val.time)) ≤
    dist p.val q.val
  have he : dist p.val q.val = max (|p.val.time - q.val.time| ^ (1 / 2 : ℝ))
      (dist p.val.space q.val.space) := by
    simpa only [parabolicPoint_time_space] using
      dist_parabolicPoint p.val.time q.val.time p.val.space q.val.space
  rw [he]
  refine max_le (le_max_right _ _) (le_max_of_le_left ?_)
  have ht := hτ.dist_le_mul p.val.time q.val.time
  rw [NNReal.coe_one,one_mul,Real.dist_eq p.val.time] at ht
  have hp : p.val.time ∈ J := p.property.1
  have hq : q.val.time ∈ J := q.property.1
  exact ht.trans (Real.self_le_rpow_of_le_one (abs_nonneg _)
    (abs_le.mpr ⟨by linarith [hp.1,hq.2],by linarith [hp.2,hq.1]⟩) (by norm_num))

/-- A smooth space-time field pulled back by a spatially localized
translation and a time contraction is smooth as a function of the
translation vector in the full parabolic Hölder norm. The time
contraction itself need not be differentiable. -/
theorem exists_smooth_background (x : E) (R : ℝ≥0) {W : Set E} (ho : IsOpen W)
    (hw : Metric.closedBall x (R : ℝ) ⊆ W)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) {H : E × ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ H (W ×ˢ J)) {τ : ℝ → ℝ} (hτ : LipschitzWith 1 τ)
    (hm : MapsTo τ J J) (hl : α ≤ 1) :
    let P := ↥(cylinder x R 1)
    ∃ g : E → ↥(holderGraph (Prod.fst : P × P → P) Prod.snd
      (fun q ↦ dist q.1 q.2 ^ (α : ℝ))),
      ContDiffAt ℝ ∞ g 0 ∧ ∀ᶠ a in 𝓝 0, ∀ p : P,
        (g a).val.1 p = H (shift χ a p.val.space,τ p.val.time) := by
  intro P
  let B := Metric.closedBall x (R : ℝ)
  let ψ := fun p : E × E ↦ shift χ p.1 p.2
  have hb : IsCompact B := isCompact_closedBall _ _
  have hψ : ContDiff ℝ ∞ ψ := contDiff_shift hχ
  have hs : ({(0 : E)} ×ˢ B) ⊆ ψ ⁻¹' W := by
    rintro ⟨a,z⟩ ⟨ha,hz⟩
    change a = 0 at ha
    change z + χ z • a ∈ W
    rw [ha,smul_zero,add_zero]
    exact hw hz
  obtain ⟨U,D,hU,hD,hu,hd,ht⟩ := generalized_tube_lemma isCompact_singleton hb
    (ho.preimage hψ.continuous) hs
  let F := fun p : E × (E × ℝ) ↦ H (ψ (p.1,p.2.1),p.2.2)
  have hF : ContDiffOn ℝ ∞ F (U ×ˢ D ×ˢ J) := by
    refine hH.comp (f := fun p : E × (E × ℝ) ↦ (ψ (p.1,p.2.1),p.2.2)) ?_ ?_
    · exact ((hψ.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_snd.comp contDiff_snd)).contDiffOn
    · exact fun p hp ↦ ⟨ht (show (p.1,p.2.1) ∈ U ×ˢ D from ⟨hp.1,hp.2.1⟩),hp.2.2⟩
  have hm' (p : P) : (p.val.space,τ p.val.time) ∈ B ×ˢ J :=
    ⟨p.property.2, hm p.property.1⟩
  exact exists_smooth_graph_of_compact hU (hu rfl)
    (hD.uniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one)) hF
    (hb.prod isCompact_Icc) ((convex_closedBall _ _).prod (convex_Icc _ _))
    (prod_mono_left hd) _ (cylinder_lip x R hτ) hm' hl

end KAWA.LocalShift
