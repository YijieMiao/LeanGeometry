module

public import MoveHolderLocal
public import ShiftHessian

/-!
# Globalizing a compactly supported coordinate translation

For comparison of the pulled-back parabolic equations, the inverse
coordinate transformation is needed on the underlying space. On the
complement of a compact subset of the chart, both maps have identity
germs. The second derivative formula identifies the original jet at
the moved point without a regularity assumption on parameter dependence.
-/

public section
namespace KAWA.LocalShift
open Filter Set
open scoped Topology ContDiff

variable {X E : Type*} [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup E]

private theorem patch_one (e : OpenPartialHomeomorph X E) {K : Set E}
    (hk : IsCompact K) (hs : K ⊆ e.target)
    (f : E → E) (hc : Continuous f) (hm : MapsTo f e.target e.target)
    (ho : ∀ z ∉ K, f z = z) :
    ∃ F : X → X, Continuous F ∧ (∀ z ∈ e.target, F (e.symm z) = e.symm (f z)) ∧
      ∀ x ∉ e.symm '' K, F =ᶠ[𝓝 x] id := by
  classical
  let F := fun x ↦ if x ∈ e.source then e.symm (f (e x)) else x
  have he (x : X) (hx : x ∉ e.symm '' K) : F =ᶠ[𝓝 x] id := by
    have hu := (hk.image_of_continuousOn (e.continuousOn_symm.mono hs)).isClosed
    filter_upwards [hu.isOpen_compl.mem_nhds hx] with y hy
    dsimp only [F,id]
    split
    · rename_i h
      have h' : e y ∉ K := fun hK ↦ hy ⟨e y,hK,e.left_inv h⟩
      rw [ho _ h',e.left_inv h]
    · rfl
  refine ⟨F,continuous_iff_continuousAt.mpr ?_,?_,he⟩
  · intro x
    by_cases hx : x ∈ e.source
    · have h := (e.continuousAt_symm (hm (e.map_source hx))).comp (x := x) (f := f ∘ e)
        (hc.continuousAt.comp (x := x) (e.continuousAt hx))
      apply h.congr
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      simp only [F,hy,ite_true,Function.comp_apply]
    · have hn : x ∉ e.symm '' K := by
        rintro ⟨z,hz,rfl⟩
        exact hx (e.map_target (hs hz))
      exact continuousAt_id.congr (he x hn).symm
  · intro z hz
    simp only [F,e.map_target hz,ite_true,e.right_inv hz]

private theorem patch (e : OpenPartialHomeomorph X E) {K : Set E}
    (hk : IsCompact K) (hs : K ⊆ e.target)
    (g : E ≃ₜ E) (hb : BijOn g e.target e.target) (ho : ∀ z ∉ K, g z = z) :
    ∃ G : X ≃ₜ X, (∀ z ∈ e.target, G (e.symm z) = e.symm (g z) ∧
      G.symm (e.symm z) = e.symm (g.symm z)) ∧
      ∀ x ∉ e.symm '' K, (G : X → X) =ᶠ[𝓝 x] id ∧ (G.symm : X → X) =ᶠ[𝓝 x] id := by
  have ht : MapsTo g.symm e.target e.target := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hb.surjOn hz
    rwa [g.symm_apply_apply]
  have hv (z : E) (hz : z ∉ K) : g.symm z = z :=
    g.injective (by rw [g.apply_symm_apply,ho _ hz])
  obtain ⟨F,hF,he,hn⟩ := patch_one e hk hs g g.continuous hb.mapsTo ho
  obtain ⟨H,hH,he',hn'⟩ := patch_one e hk hs g.symm g.symm.continuous ht hv
  have h (x : X) : H (F x) = x ∧ F (H x) = x := by
    by_cases hx : x ∈ e.symm '' K
    · obtain ⟨z,hz,rfl⟩ := hx
      have hu := hs hz
      rw [he _ hu,he' _ (hb.mapsTo hu),g.symm_apply_apply,
        he' _ hu,he _ (ht hu),g.apply_symm_apply]
      exact ⟨rfl,rfl⟩
    · have hf : F x = x := (hn x hx).self_of_nhds
      have hh : H x = x := (hn' x hx).self_of_nhds
      rw [hf,hh]
      exact ⟨rfl,hf⟩
  let G : X ≃ₜ X :=
    { toFun := F, invFun := H, left_inv := fun x ↦ (h x).1,
      right_inv := fun x ↦ (h x).2, continuous_toFun := hF, continuous_invFun := hH }
  exact ⟨G,fun z hz ↦ ⟨he z hz, he' z hz⟩,fun x hx ↦ ⟨hn x hx,hn' x hx⟩⟩

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The same parameters work for all points, including on the chart
boundary. For any scalar field, the jet of the pullback by the inverse
global map is recovered directly from the jet at the unshifted point. -/
theorem eventually_global_translation (e : OpenPartialHomeomorph X E) {χ : E → ℝ}
    (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (hb : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hs : tsupport χ ⊆ e.target) :
    ∀ᶠ a in 𝓝 (0 : E), ∃ G : X ≃ₜ X,
      (∀ x ∉ e.symm '' tsupport χ, (G : X → X) =ᶠ[𝓝 x] id ∧
        (G.symm : X → X) =ᶠ[𝓝 x] id) ∧
      ∀ z ∈ e.target, shift χ a z ∈ e.target ∧ G (e.symm z) = e.symm (shift χ a z) ∧
        ∀ f : X → ℝ, ContDiffAt ℝ 2 (f ∘ e.symm) z →
          let u := f ∘ G.symm ∘ e.symm
          ContDiffAt ℝ 2 u (shift χ a z) ∧
            recover χ a z (fderiv ℝ (f ∘ e.symm) z, fderiv ℝ (fderiv ℝ (f ∘ e.symm)) z) =
              (fderiv ℝ u (shift χ a z),fderiv ℝ (fderiv ℝ u) (shift χ a z)) := by
  filter_upwards [eventually_local_translation hc hk hb] with a h
  obtain ⟨g,hg,_,hg',_,_,hU,hD⟩ := h
  have he (z : E) : g z = shift χ a z := hg z
  have ho (z : E) (hz : z ∉ tsupport χ) : g z = z := by
    rw [hg, image_eq_zero_of_notMem_tsupport hz, zero_smul, add_zero]
  have hT := hU _ hs
  obtain ⟨G,hG,he'⟩ := patch e hk hs g hT ho
  refine ⟨G,he',?_⟩
  intro z hz
  have hm : shift χ a z ∈ e.target := he z ▸ hT.mapsTo hz
  have hEq (w : E) (hw : w ∈ e.target) : G (e.symm w) = e.symm (shift χ a w) :=
    (hG w hw).1.trans (congrArg e.symm (he w))
  refine ⟨hm,hEq z hz,?_⟩
  intro f hf u
  have hu : ContDiffAt ℝ 2 u (shift χ a z) := by
    rw [← he z]
    have h1 : ContDiffAt ℝ 2 (f ∘ e.symm) (g.symm (g z)) := by
      rwa [g.symm_apply_apply]
    apply (h1.comp (g z) (hg'.contDiffAt.of_le (by simp))).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds (hT.mapsTo hz)] with w hw
    simp only [u,Function.comp_apply,(hG w hw).2]
  have hcomp : u ∘ shift χ a =ᶠ[𝓝 z] f ∘ e.symm := by
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    simp only [Function.comp_apply,u,← hEq w hw,G.symm_apply_apply]
  have hn : 1 + fderiv ℝ χ z a ≠ 0 := by linarith only [(hD z).1]
  refine ⟨hu,?_⟩
  have h' := recover_comp hc hn hu
  rwa [hcomp.fderiv_eq,hcomp.fderiv.fderiv_eq] at h'

end KAWA.LocalShift
