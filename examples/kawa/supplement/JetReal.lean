module

public import JetTransfer
import all JetTransfer
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Jointly continuous real spatial derivatives of a supported chart function

The chain and product rules express both derivatives in the measuring
chart in terms of the Euclidean value, gradient and Hessian. The resulting
map is homogeneous in these three inputs. Bounding it over a compact part
of the overlap and the closed unit ball gives a constant independent of
the time interval and the local solution. Off the overlap the compact
support gives local vanishing.
-/

public section
noncomputable section
namespace KAWA.Cutoff

open Set Filter ContinuousLinearMap
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal Topology Manifold ContDiff

set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000

variable {n : ℕ} {ι : Type*} [Fintype ι]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {α C D t r : ℝ≥0}

local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "Grad" => (V →L[ℝ] ℝ)
local notation "Cov" => (EU →L[ℝ] ℝ)
local notation "Input" => ((ℝ × Cov) × (EU →L[ℝ] Cov))
local notation "Output" => (Grad × (V →L[ℝ] Grad))

private def chartJets (f : V → ℝ) (z : V) : Output :=
  (fderiv ℝ f z, fderiv ℝ (fderiv ℝ f) z)

private def inputJets (u : EU → ℝ) (y : EU) : Input :=
  ((u y, fderiv ℝ u y), fderiv ℝ (fderiv ℝ u) y)

private def transformJets (g : V → ℝ) (ψ : V → EU) (z : V) (p : Input) : Output :=
  let A := fderiv ℝ ψ z
  let B := fderiv ℝ (fderiv ℝ ψ) z
  let w := p.1.2.comp A
  let H := (compL ℝ V EU ℝ p.1.2).comp B +
    ((compL ℝ V EU ℝ).flip A).comp (p.2.comp A)
  let d := fderiv ℝ g z
  let h := fderiv ℝ (fderiv ℝ g) z
  (g z • w + p.1.1 • d, g z • H + smulRightL ℝ V Grad d w +
    (p.1.1 • h + smulRightL ℝ V Grad w d))

private theorem transform_formula {ψ : V → EU} {g : V → ℝ} {u : EU → ℝ} {z : V}
    (hg : ContDiffAt ℝ 2 g z) (hψ : ContDiffAt ℝ 2 ψ z) (hu : ContDiffAt ℝ 2 u (ψ z)) :
    chartJets (g * (u ∘ ψ)) z = transformJets g ψ z (inputJets u (ψ z)) := by
  have hd := hψ.differentiableAt (by norm_num)
  have hv := hu.differentiableAt (by norm_num)
  have hc := hv.hasFDerivAt.comp z hd.hasFDerivAt
  have H := ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt.comp
    z hd.hasFDerivAt).clm_comp
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have he : fderiv ℝ (u ∘ ψ) =ᶠ[𝓝 z] fun y => (fderiv ℝ u (ψ y)).comp (fderiv ℝ ψ y) := by
    filter_upwards [hψ.eventually (by simp), hψ.continuousAt.eventually
      (hu.eventually (by simp))] with y hy hy'
    exact fderiv_comp y (hy'.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  have hh := H.congr_of_eventuallyEq he
  have h₁ := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have h₂ := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have hmul : fderiv ℝ (g * (u ∘ ψ)) =ᶠ[𝓝 z]
      g • fderiv ℝ (u ∘ ψ) + (u ∘ ψ) • fderiv ℝ g := by
    filter_upwards [hg.eventually (by simp), (hu.comp z hψ).eventually (by simp)]
      with y hy hy'
    exact fderiv_mul (hy.differentiableAt (by norm_num)) (hy'.differentiableAt (by norm_num))
  unfold chartJets
  rw [(h₁.mul hc).fderiv, (((h₁.smul hh).add (hc.smul h₂)).congr_of_eventuallyEq hmul).fderiv,
    hc.fderiv]
  rfl

private theorem transform_scale (g : V → ℝ) (ψ : V → EU) (z : V) (p : Input) (a : ℝ) :
    transformJets g ψ z (a • p) = a • transformJets g ψ z p := by
  apply Prod.ext
  · ext v
    simp [transformJets]
    ring
  · ext v w
    simp [transformJets]
    ring

private theorem transform_cont {ψ : V → EU} {g : V → ℝ} {z : V}
    (hg : ContDiffAt ℝ 2 g z) (hψ : ContDiffAt ℝ 2 ψ z) (p : Input) :
    ContinuousAt (fun y : V × Input => transformJets g ψ y.1 y.2) (z,p) := by
  have h₀ := hg.continuousAt
  have h₁ := hg.fderiv_right (m := 1) (by norm_num)
  have hd := h₁.continuousAt
  have h₂ := (h₁.fderiv_right (m := 0) (by norm_num)).continuousAt
  have h₃ := hψ.fderiv_right (m := 1) (by norm_num)
  have hd' := h₃.continuousAt
  have h₄ := (h₃.fderiv_right (m := 0) (by norm_num)).continuousAt
  unfold transformJets
  fun_prop

private theorem transform_bound {ψ : V → EU} {g : V → ℝ} {S : Set V} (hk : IsCompact S)
    (hg : ∀ z ∈ S, ContDiffAt ℝ 2 g z) (hψ : ∀ z ∈ S, ContDiffAt ℝ 2 ψ z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ S, ∀ p : Input, ‖transformJets g ψ z p‖ ≤ B * ‖p‖ := by
  let T := fun y : V × Input => transformJets g ψ y.1 y.2
  have hc : ContinuousOn T (S ×ˢ Metric.closedBall (0 : Input) 1) :=
    fun q hq => (transform_cont (hg _ hq.1) (hψ _ hq.1) q.2).continuousWithinAt
  obtain ⟨b,hb⟩ := (hk.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hc
  refine ⟨max b 0, le_max_right _ _, ?_⟩
  intro z hz p
  by_cases hp : p = 0
  · subst p
    have h : transformJets g ψ z 0 = 0 := by simpa using transform_scale g ψ z 0 0
    simp [h]
  have hp' := norm_pos_iff.mpr hp
  have hm : ‖p‖⁻¹ • p ∈ Metric.closedBall (0 : Input) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hp'.ne']
  have h : ‖transformJets g ψ z (‖p‖⁻¹ • p)‖ ≤ max b 0 :=
    (hb (z,_) ⟨hz,hm⟩).trans (le_max_left _ _)
  rw [transform_scale, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hp', mul_comm] at h
  exact h

private theorem overlap_jets {ψ : V → EU} {g : V → ℝ} {S : Set V} {x : EU}
    (hk : IsCompact S) (hg : ∀ z ∈ S, ContDiffAt ℝ 2 g z)
    (hψ : ∀ z ∈ S, ContDiffAt ℝ 2 ψ z) (hm : MapsTo ψ S (Metric.closedBall x (r : ℝ)))
    (ha : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t C D : ℝ≥0) (u : ℝ → EU → ℝ),
      IsParabolicC2On (cylinder x r t) u →
      eParabolicC2HolderGaugeOn α (cylinder x r t) u ≤ C →
      Controlled α D (cylinder x r t) (lower u) →
      ∀ f : ℝ → V → ℝ, (∀ τ ∈ Icc 0 (t : ℝ), ∀ z ∈ S,
        f τ =ᶠ[𝓝 z] g * (u τ ∘ ψ)) →
      let Q := Icc 0 (t : ℝ) ×ˢ S
      (∀ p ∈ Q, ContDiffAt ℝ 2 (f p.1) p.2) ∧
      ContinuousOn (fun p => chartJets (f p.1) p.2) Q ∧
      ∀ p ∈ Q, ‖chartJets (f p.1) p.2‖ ≤ B * ((C : ℝ) + D) := by
  obtain ⟨B,hB,hbound⟩ := transform_bound hk hg hψ
  refine ⟨B,hB,?_⟩
  intro t C D u hu hc hd f hlocal Q
  let q := fun p : ℝ × V => parabolicPoint p.1 (ψ p.2)
  let I := fun p : ℝ × V => inputJets (u p.1) (ψ p.2)
  have hm' : MapsTo q Q (cylinder x r t) := fun _ h => ⟨h.1, hm h.2⟩
  have hq : ContinuousOn q Q := by
    have hψ' : ContinuousOn ψ S := fun z hz => (hψ z hz).continuousAt.continuousWithinAt
    exact ((Metric.Snowflaking.continuous_toSnowflaking.comp continuous_fst).continuousOn.prodMk
      (hψ'.comp continuous_snd.continuousOn (fun _ h => h.2)))
  have hsp (p : ℝ × V) (hp : p ∈ Q) : ContDiffAt ℝ 2 (u p.1) (ψ p.2) :=
    hu.1 _ (hm' hp)
  have hj (p : ℝ × V) (hp : p ∈ Q) :
      chartJets (f p.1) p.2 = transformJets g ψ p.2 (I p) := by
    have he := hlocal p.1 hp.1 p.2 hp.2
    unfold chartJets
    rw [he.fderiv_eq (𝕜 := ℝ), (he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    exact transform_formula (hg _ hp.2) (hψ _ hp.2) (hsp p hp)
  have hh := hessian_control hc
  refine ⟨fun p hp => ((hg _ hp.2).mul ((hsp p hp).comp p.2 (hψ _ hp.2))).congr_of_eventuallyEq
    (hlocal p.1 hp.1 p.2 hp.2), ?_, ?_⟩
  · have hlow := continuousOn_iff_continuous_domRestrict.mpr (hd.2.continuous ha)
    have hhigh := continuousOn_iff_continuous_domRestrict.mpr (hh.2.continuous ha)
    have hI : ContinuousOn I Q := (hlow.prodMk hhigh).comp hq hm'
    have hs : ContinuousOn (fun p : ℝ × V => transformJets g ψ p.2 (I p)) Q :=
      fun p hp => (transform_cont (hg _ hp.2) (hψ _ hp.2) (I p)).comp_continuousWithinAt_of_eq
        ((continuous_snd.continuousOn.prodMk hI) p hp) rfl
    exact hs.congr fun p hp => hj p hp
  · intro p hp
    rw [hj p hp]
    apply (hbound _ hp.2 _).trans
    apply mul_le_mul_of_nonneg_left _ hB
    exact max_le ((hd.1 _ (hm' hp)).trans (le_add_of_nonneg_left C.coe_nonneg))
      ((hh.1 _ (hm' hp)).trans (le_add_of_nonneg_right D.coe_nonneg))

private theorem glue_jets {S A B : Set V} (hc : S = A ∪ B) (ha : IsClosed A)
    (hb : IsClosed B) {f : ℝ → V → ℝ} {I : Set ℝ} (hi : IsClosed I)
    {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ p ∈ I ×ˢ A, ContDiffAt ℝ 2 (f p.1) p.2)
    (hj : ContinuousOn (fun p => chartJets (f p.1) p.2) (I ×ˢ A))
    (hn : ∀ p ∈ I ×ˢ A, ‖chartJets (f p.1) p.2‖ ≤ M)
    (hz : ∀ p ∈ I ×ˢ B, f p.1 =ᶠ[𝓝 p.2] 0) :
    (∀ p ∈ I ×ˢ S, ContDiffAt ℝ 2 (f p.1) p.2) ∧
    ContinuousOn (fun p => fderiv ℝ (f p.1) p.2) (I ×ˢ S) ∧
    ContinuousOn (fun p => fderiv ℝ (fderiv ℝ (f p.1)) p.2) (I ×ˢ S) ∧
    ∀ p ∈ I ×ˢ S, ‖fderiv ℝ (f p.1) p.2‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ (f p.1)) p.2‖ ≤ M := by
  have h0 (p : ℝ × V) (hp : p ∈ I ×ˢ B) : chartJets (f p.1) p.2 = 0 := by
    have he := hz p hp
    unfold chartJets
    rw [he.fderiv_eq (𝕜 := ℝ), (he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    simp
  have hj' : ContinuousOn (fun p => chartJets (f p.1) p.2) (I ×ˢ B) :=
    continuousOn_const.congr fun p hp => h0 p hp
  rw [hc, prod_union]
  have hj'' := hj.union_of_isClosed hj' (hi.prod ha) (hi.prod hb)
  refine ⟨?_, hj''.fst, hj''.snd, ?_⟩
  · rintro p (h | h)
    · exact hf p h
    · exact contDiffAt_const.congr_of_eventuallyEq (hz p h)
  · intro p hp
    have h : ‖chartJets (f p.1) p.2‖ ≤ M := by
      rcases hp with h | h
      · exact hn p h
      · rw [h0 p h, norm_zero]
        exact hM
    exact max_le_iff.mp h

variable [T2Space X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] in
private theorem split_support (L : EU ≃L[ℝ] V) (x : EU) (r : ℝ≥0) (a e : Chart n X)
    {K : Set V} (hk : IsCompact K) (he : K ⊆ e.val.target)
    (hm : MapsTo L (Metric.closedBall x (r : ℝ)) a.val.target)
    {χ : EU → ℝ} (hs : tsupport χ ⊆ Metric.ball x (r : ℝ)) :
    ∃ A B : Set V, K = A ∪ B ∧ IsCompact A ∧ IsClosed B ∧
      (∀ z ∈ A, e.val.symm z ∈ a.val.source) ∧
      (∀ z ∈ A, L.symm (a.val (e.val.symm z)) ∈ Metric.closedBall x (r : ℝ)) ∧
      ∀ (f : X → ℝ) (u : EU → ℝ),
        (∀ y ∈ a.val.source, f y = χ (L.symm (a.val y)) * u (L.symm (a.val y))) →
        (∀ y ∉ a.val.source, f y = 0) →
        ∀ z ∈ B, f ∘ e.val.symm =ᶠ[𝓝 z] 0 := by
  let W := a.val.source ∩ a.val ⁻¹' (L.symm ⁻¹' Metric.ball x (r : ℝ))
  let φ := a.val.symm ∘ L
  let S := φ '' Metric.closedBall x (r : ℝ)
  let A := K ∩ e.val.symm ⁻¹' S
  let B := K ∩ e.val.symm ⁻¹' Wᶜ
  have hw : IsOpen W := a.val.continuousOn.isOpen_inter_preimage a.val.open_source
    (Metric.isOpen_ball.preimage L.symm.continuous)
  have hφ : ContinuousOn φ (Metric.closedBall x (r : ℝ)) :=
    a.val.continuousOn_symm.comp L.continuous.continuousOn hm
  have hc : IsClosed S := ((isCompact_closedBall _ _).image_of_continuousOn hφ).isClosed
  have hsym := e.val.continuousOn_symm.mono he
  have ha : IsCompact A := hk.of_isClosed_subset
    (hsym.preimage_isClosed_of_isClosed hk.isClosed hc) inter_subset_left
  have hb : IsClosed B := hsym.preimage_isClosed_of_isClosed hk.isClosed hw.isClosed_compl
  have heq : K = A ∪ B := by
    refine Subset.antisymm ?_ (union_subset inter_subset_left inter_subset_left)
    intro z hz
    by_cases h : e.val.symm z ∈ W
    · left
      refine ⟨hz, _, Metric.ball_subset_closedBall h.2, ?_⟩
      exact (congrArg a.val.symm (L.apply_symm_apply _)).trans (a.val.left_inv h.1)
    · exact Or.inr ⟨hz,h⟩
  refine ⟨A,B,heq,ha,hb,?_,?_,?_⟩
  · rintro z ⟨_,y,hy,hz⟩
    rw [← hz]
    exact a.val.map_target (hm hy)
  · rintro z ⟨_,y,hy,hz⟩
    rw [← hz]
    simpa only [φ, Function.comp_apply, a.val.right_inv (hm hy), L.symm_apply_apply] using! hy
  · intro f u hval hzero z hz
    have hs' := hs.trans Metric.ball_subset_closedBall
    have hclose : IsClosed (φ '' tsupport χ) :=
      (((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport χ) hs').image_of_continuousOn
        (hφ.mono hs')).isClosed
    have hnot : e.val.symm z ∉ φ '' tsupport χ := by
      rintro ⟨y,hy,hz'⟩
      apply hz.2
      rw [← hz']
      refine ⟨a.val.map_target (hm (hs' hy)), ?_⟩
      change L.symm (a.val (a.val.symm (L y))) ∈ Metric.ball x (r : ℝ)
      rw [a.val.right_inv (hm (hs' hy)), L.symm_apply_apply]
      exact hs hy
    have hv := e.val.continuousOn_symm.continuousAt (e.val.open_target.mem_nhds (he hz.1))
    filter_upwards [hv.eventually (hclose.isOpen_compl.eventually_mem hnot)] with w hw'
    by_cases ha' : e.val.symm w ∈ a.val.source
    · have hχ : χ (L.symm (a.val (e.val.symm w))) = 0 := by
        by_contra hn
        apply hw'
        refine ⟨_, subset_tsupport χ hn, ?_⟩
        exact (congrArg a.val.symm (L.apply_symm_apply _)).trans (a.val.left_inv ha')
      simp only [Function.comp_apply, hval _ ha', hχ, zero_mul, Pi.zero_apply]
    · exact hzero _ ha'

/-- For a function given by a supported cutoff in one chart, its first
and second real derivatives in any measuring chart are jointly continuous
on the closed spacetime patch. Both estimates use one common constant
chosen before the time, the two input bounds and the solution. -/
theorem exists_cutoff_real_jets (L : EU ≃L[ℝ] V) (x : EU) (r : ℝ≥0) (a e : Chart n X)
    {K : Set V} (hk : IsCompact K) (he : K ⊆ e.val.target)
    (hm : MapsTo L (Metric.closedBall x (r : ℝ)) a.val.target)
    {χ : EU → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Metric.ball x (r : ℝ))
    (ha : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≤ (1 : ℝ≥0), ∀ C D : ℝ≥0, ∀ u : ℝ → EU → ℝ,
      IsParabolicC2On (cylinder x r t) u →
      eParabolicC2HolderGaugeOn α (cylinder x r t) u ≤ C →
      Controlled α D (cylinder x r t) (lower u) →
      ∀ v : ℝ → X → ℝ,
        (∀ τ ∈ Icc 0 (t : ℝ), ∀ y ∈ a.val.source,
          v τ y = χ (L.symm (a.val y)) * u τ (L.symm (a.val y))) →
        (∀ τ ∈ Icc 0 (t : ℝ), ∀ y ∉ a.val.source, v τ y = 0) →
        let f := fun τ => v τ ∘ e.val.symm
        let Q := Icc 0 (t : ℝ) ×ˢ K
        (∀ p ∈ Q, ContDiffAt ℝ 2 (f p.1) p.2) ∧
        ContinuousOn (fun p => fderiv ℝ (f p.1) p.2) Q ∧
        ContinuousOn (fun p => fderiv ℝ (fderiv ℝ (f p.1)) p.2) Q ∧
        ∀ p ∈ Q, ‖fderiv ℝ (f p.1) p.2‖ ≤ B * ((C : ℝ) + D) ∧
          ‖fderiv ℝ (fderiv ℝ (f p.1)) p.2‖ ≤ B * ((C : ℝ) + D) := by
  obtain ⟨A,Z,hK,hA,hZ,hsA,hmA,hz⟩ := split_support L x r a e hk he hm hs
  have hsub : A ⊆ e.val.target := (show A ⊆ K by rw [hK]; exact subset_union_left).trans he
  let φ := a.val ∘ e.val.symm
  let ψ := L.symm ∘ φ
  have hψ (z : V) (hz : z ∈ A) : ContDiffAt ℝ 2 ψ z := by
    have h := chart_change_contDiffAt e a (hsub hz) (hsA _ hz)
    exact L.symm.contDiff.contDiffAt.comp z ((h.of_le (m := 2) (by simp)).restrict_scalars ℝ)
  have hg (z : V) (hz : z ∈ A) : ContDiffAt ℝ 2 (χ ∘ ψ) z :=
    (hχ.of_le (m := 2) (by simp)).contDiffAt.comp z (hψ z hz)
  obtain ⟨B,hB,H⟩ := overlap_jets (x := x) (r := r) hA hg hψ hmA ha
  refine ⟨B,hB,?_⟩
  intro t _ C D u hu hc hd v hval hzero f Q
  have hlocal (τ : ℝ) (hτ : τ ∈ Icc 0 (t : ℝ)) (z : V) (hz : z ∈ A) :
      f τ =ᶠ[𝓝 z] (χ ∘ ψ) * (u τ ∘ ψ) := by
    have h := e.val.continuousOn_symm.continuousAt (e.val.open_target.mem_nhds (hsub hz))
    filter_upwards [h.eventually (a.val.open_source.eventually_mem (hsA z hz))] with y hy
    exact hval _ hτ _ hy
  obtain ⟨hf,hj,hn⟩ := H t C D u hu hc hd f hlocal
  exact glue_jets hK hA.isClosed hZ isClosed_Icc (mul_nonneg hB (by positivity))
    hf hj hn (fun p hp => hz (v p.1) (u p.1) (hval p.1 hp.1) (hzero p.1 hp.1) p.2 hp.2)

end KAWA.Cutoff
