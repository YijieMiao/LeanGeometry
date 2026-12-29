import UniPlaneDeck
import DiscAtlas

/-! # Proper discontinuity for a free group of covering transformations -/

noncomputable section
namespace KAWA.Uni
open Set Filter Topology TopologicalSpace RiemannDynamics KAWA.Disc
open scoped Manifold ContDiff Pointwise
local notation "V" => (Fin 1 → ℂ)
local notation "J" => 𝓘(ℂ,V)
local notation "C" => 𝓘(ℂ)
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


/-- Over a Hausdorff space the transporter of two compact sets is finite.
On the compact fiber product, the unique transporter is locally constant. -/
theorem proper_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (G : Type*) [Group G] [MulAction G X] [IsCancelSMul G X] [ContinuousConstSMul G X]
    (p : X → Y) (hp : IsLocalHomeomorph p)
    (hf : ∀ u v, p u = p v ↔ ∃ g : G, g • u = v) :
    ProperlyDiscontinuousSMul G X := by
  classical
  rw [properlyDiscontinuousSMul_iff]
  intro K L hK hL
  let S := (K ×ˢ L) ∩ {z : X × X | p z.1 = p z.2}
  have hc : IsCompact S := (hK.prod hL).inter_right
    (isClosed_eq (hp.continuous.comp continuous_fst) (hp.continuous.comp continuous_snd))
  have htr : ∀ z : X × X, ∃ g : G, z ∈ S → g • z.1 = z.2 := by
    intro z
    by_cases h : z ∈ S
    · obtain ⟨g,hg⟩ := (hf _ _).mp h.2
      exact ⟨g,fun _ ↦ hg⟩
    · exact ⟨1,fun hz ↦ (h hz).elim⟩
  choose f h using htr
  let U (z : X × X) := {w : X × X | w ∈ S → f w = f z}
  have hU : ∀ z ∈ S, U z ∈ 𝓝 z := by
    intro z hz
    obtain ⟨e,he,hpe⟩ := hp z.2
    have ho : e.source ∈ 𝓝 z.2 := e.open_source.mem_nhds he
    have hm : ∀ᶠ w : X × X in 𝓝 z, f z • w.1 ∈ e.source :=
      (continuous_const_smul (f z) |>.comp continuous_fst).continuousAt
        (show e.source ∈ 𝓝 (f z • z.1) by rw [h z hz]; exact ho)
    filter_upwards [hm, continuous_snd.continuousAt ho] with w hw hw' hS
    apply IsCancelSMul.right_cancel _ _ w.1
    rw [h w hS]
    apply e.injOn hw' hw
    have heq := (hf w.1 (f z • w.1)).mpr ⟨f z,rfl⟩
    rw [← hpe]
    exact hS.2.symm.trans heq
  obtain ⟨t,_,ht⟩ := hc.elim_nhds_subcover U hU
  apply (t.finite_toSet.image f).subset
  rintro g ⟨_, ⟨u,hu,rfl⟩,hgu⟩
  have hs : (u,g • u) ∈ S := ⟨⟨hu,hgu⟩,(hf _ _).mpr ⟨g,rfl⟩⟩
  obtain ⟨z,hz,hw⟩ := mem_iUnion₂.mp (ht hs)
  refine ⟨z,hz,?_⟩
  rw [← (show f (u,g • u) = f z from hw hs)]
  exact IsCancelSMul.right_cancel _ _ u (h _ hs)

end KAWA.Uni
