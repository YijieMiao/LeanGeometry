module

public import JoinAt
import Mathlib.Tactic.Linarith

/-! # Joint continuity across a time slice from spatially uniform limits -/

public section
namespace KAWA
open Set Filter
open scoped Topology

variable {T S : ℝ} {E F : Type*} [TopologicalSpace E] [LocallyCompactSpace E]
  [MetricSpace F] {U : Set E}

theorem continuousOn_joinAt (ho : IsOpen U)
    {f g : ℝ → E → F}
    (hf : ContinuousOn (fun p : ℝ × E ↦ f p.1 p.2) (Ico 0 T ×ˢ U))
    (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Ico 0 S ×ˢ U))
    (hl : ∀ K : Set E, IsCompact K → K ⊆ U → TendstoUniformlyOn f (g 0) (𝓝[<] T) K) :
    ContinuousOn (fun p : ℝ × E ↦ joinAt T f g p.1 p.2) (Ico 0 (T+S) ×ˢ U) := by
  let W := Ico 0 (T+S) ×ˢ U
  let L := Ico 0 T ×ˢ U
  let R := Ico T (T+S) ×ˢ U
  let h := fun p : ℝ × E ↦ joinAt T f g p.1 p.2
  have hL : ContinuousOn h L := hf.congr fun p hp ↦ by
    unfold h
    rw [joinAt_left _ _ hp.1.2]
  have hR : ContinuousOn h R := by
    have c : Continuous (fun p : ℝ × E ↦ (p.1-T,p.2)) := by fun_prop
    have m : MapsTo (fun p : ℝ × E ↦ (p.1-T,p.2)) R (Ico 0 S ×ˢ U) :=
      fun _ hp ↦ ⟨⟨sub_nonneg.mpr hp.1.1,by linarith only [hp.1.2]⟩,hp.2⟩
    exact (hg.comp c.continuousOn m).congr fun p hp ↦ by
      unfold h
      rw [joinAt_right _ _ hp.1.1]
      rfl
  rintro ⟨t,z⟩ ht
  change ContinuousWithinAt h W (t,z)
  rcases lt_trichotomy t T with hlt|he|hgt
  · apply (hL _ ⟨⟨ht.1.1,hlt⟩,ht.2⟩).mono_of_mem_nhdsWithin
    have hp : ∀ᶠ p : ℝ × E in 𝓝 (t,z), p.1 < T :=
      continuousAt_fst.eventually (gt_mem_nhds hlt)
    filter_upwards [self_mem_nhdsWithin,hp.filter_mono nhdsWithin_le_nhds] with p h₁ h₂
    exact ⟨⟨h₁.1.1,h₂⟩,h₁.2⟩
  · subst t
    obtain ⟨K,hk,hi,hs⟩ := exists_compact_subset ho (show z ∈ U from ht.2)
    let l := 𝓝[L] (T,z)
    have h₁ : Tendsto (fun p : ℝ × E ↦ p.1) l (𝓝[<] T) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuousAt_fst.continuousWithinAt,
        eventually_mem_nhdsWithin.mono (fun _ hp ↦ hp.1.2)⟩
    have h₂ : Tendsto (fun p : ℝ × E ↦ p.2) l (𝓝[K] z) :=
      (continuousAt_snd.continuousWithinAt : Tendsto Prod.snd l (𝓝 z)).mono_right
        (by rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)])

    have h₃ : TendstoUniformlyOn (fun p : ℝ × E ↦ f p.1) (g 0) l K :=
      Metric.tendstoUniformlyOn_iff.mpr fun ε he ↦
        h₁.eventually (Metric.tendstoUniformlyOn_iff.mp (hl K hk hs) ε he)
    have hS : 0 < S := by linarith only [show T < T+S from ht.1.2]
    have hgc : ContinuousOn (g 0) K :=
      hg.comp (f := fun z : E ↦ ((0:ℝ),z)) (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hx ↦ ⟨⟨le_rfl,hS⟩,hs hx⟩)
    have hleft : ContinuousWithinAt h L (T,z) := by
      change Tendsto h l (𝓝 (joinAt T f g T z))
      rw [joinAt_self]
      refine (h₃.tendsto_comp (hgc _ (interior_subset hi)) h₂).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      unfold h
      rw [joinAt_left _ _ hp.1.2]
    refine (hleft.union (hR (T,z) ⟨⟨le_rfl,ht.1.2⟩,ht.2⟩)).mono ?_
    intro p hp
    rcases lt_or_ge p.1 T with h₁|h₂
    · exact Or.inl ⟨⟨hp.1.1,h₁⟩,hp.2⟩
    · exact Or.inr ⟨⟨h₂,hp.1.2⟩,hp.2⟩
  · apply (hR (t,z) ⟨⟨hgt.le,ht.1.2⟩,ht.2⟩).mono_of_mem_nhdsWithin
    have hp : ∀ᶠ p : ℝ × E in 𝓝 (t,z), T < p.1 :=
      continuousAt_fst.eventually (lt_mem_nhds hgt)
    filter_upwards [self_mem_nhdsWithin,hp.filter_mono nhdsWithin_le_nhds] with p h₁ h₂
    exact ⟨⟨h₂.le,h₁.1.2⟩,h₁.2⟩

end KAWA
