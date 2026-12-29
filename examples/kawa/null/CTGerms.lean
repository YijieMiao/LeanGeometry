module

public import LeanGeometry.Analysis.PDE.SingularNormalization

/-! # Continuous differences at common poles, including the Richberg boundary test -/

public section
noncomputable section
namespace KAWA.CT
open Set Filter
open scoped Topology
variable {X : Type*} [TopologicalSpace X] {x : X} {u v w : X → WithBot ℝ}
set_option maxHeartbeats 850000

/-- A continuous difference near a specified point. The equality holds
on a neighbourhood, even on the common pole set. -/
@[expose] def DiffAt (u v : X → WithBot ℝ) (x : X) : Prop :=
  ∃ d : X → ℝ, (∀ᶠ y in 𝓝 x, ContinuousAt d y) ∧ ∀ᶠ y in 𝓝 x, u y = v y + ↑(d y)

theorem DiffAt.poles (h : DiffAt u v x) : u x = ⊥ ↔ v x = ⊥ := by
  obtain ⟨d,_,hd⟩ := h
  rw [hd.self_of_nhds, WithBot.add_eq_bot, or_iff_left WithBot.coe_ne_bot]

theorem DiffAt.trans (h : DiffAt u v x) (k : DiffAt v w x) : DiffAt u w x := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨d,hd,k⟩ := k
  refine ⟨d + a,(hd.and ha).mono fun _ h ↦ h.1.add h.2,?_⟩
  filter_upwards [h,k] with y hy ky
  rw [hy,ky,add_assoc,Pi.add_apply,WithBot.coe_add]

theorem DiffAt.symm (h : DiffAt u v x) : DiffAt v u x := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨-a,ha.mono fun _ h ↦ h.neg,?_⟩
  filter_upwards [h] with y hy
  rw [hy,add_assoc,Pi.neg_apply,← WithBot.coe_add,add_neg_cancel,WithBot.coe_zero,add_zero]

theorem DiffAt.shift (h : DiffAt u v x) {g : X → ℝ} (hg : ∀ᶠ y in 𝓝 x, ContinuousAt g y) :
    DiffAt (fun y ↦ u y + ↑(g y)) v x :=
  DiffAt.trans ⟨_,hg,Eventually.of_forall fun _ ↦ rfl⟩ h

theorem continuousAt_add_finite (h : ContinuousAt u x) {g : X → ℝ} (hg : ContinuousAt g x) :
    ContinuousAt (fun y ↦ u y + ↑(g y)) x := by
  by_cases hx : u x = ⊥
  · apply tendsto_order.mpr
    simp only [hx,WithBot.bot_add,not_lt_bot,false_implies,forall_const,true_and]
    intro a ha
    obtain ⟨r,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ha)
    have hh : u x < ↑(r - (g x + 1)) := by rw [hx]; exact WithBot.bot_lt_coe _
    filter_upwards [h.eventually (gt_mem_nhds hh),
      hg.eventually (gt_mem_nhds (lt_add_one (g x)))] with y hy hy'
    rcases eq_or_ne (u y) ⊥ with hbot|hn
    · rwa [hbot,WithBot.bot_add]
    obtain ⟨s,hs⟩ := WithBot.ne_bot_iff_exists.mp hn
    rw [← hs,WithBot.coe_lt_coe] at hy
    rw [← hs,← WithBot.coe_add,WithBot.coe_lt_coe]
    exact (add_lt_add hy hy').trans_eq (sub_add_cancel _ _)
  have hc : ContinuousAt (fun y ↦ (u y).unbotD 0) x := (WithBot.tendsto_unbotD 0 hx).comp h
  apply (WithBot.continuous_coe.continuousAt.comp (hc.add hg)).congr
  filter_upwards [h.eventually_ne hx] with y hy
  obtain ⟨s,hs⟩ := WithBot.ne_bot_iff_exists.mp hy
  simp only [Function.comp_apply,Pi.add_apply,← hs,WithBot.unbotD_coe,WithBot.coe_add]

theorem DiffAt.continuousAt (h : DiffAt u v x) (hv : ContinuousAt v x) : ContinuousAt u x := by
  obtain ⟨d,hd,he⟩ := h
  exact (continuousAt_add_finite hv hd.self_of_nhds).congr (EventuallyEq.symm he)

/-- Agreement along a dense finite part determines the extended difference
at a pole. Compare non-strictly at poles and strictly in the real correction. -/
theorem DiffAt.boundary (h : DiffAt u v x)
    (hf : ∃ᶠ y in 𝓝 x, u y = v y ∧ v y ≠ ⊥)
    {g k : X → ℝ} (hg : ContinuousAt g x) (hk : ContinuousAt k x) (hlt : g x < k x) :
    ∀ᶠ y in 𝓝 x, u y + ↑(g y) ≤ v y + ↑(k y) := by
  obtain ⟨d,hd,he⟩ := h
  have h0 : d x = 0 := by
    by_contra hn
    obtain ⟨y,⟨hy,hne⟩,hy',hny⟩ := (hf.and_eventually
      (he.and (hd.self_of_nhds.eventually_ne hn))).exists
    apply hny
    apply WithBot.coe_eq_coe.mp
    apply WithBot.add_left_cancel hne
    rw [WithBot.coe_zero,add_zero,← hy',hy]
  have hlt' : (d + g) x < k x := by rwa [Pi.add_apply,h0,zero_add]
  filter_upwards [he,(hd.self_of_nhds.add hg).eventually_lt hk hlt'] with y hy hky
  rw [hy,add_assoc,← WithBot.coe_add]
  exact add_le_add_right (WithBot.coe_le_coe.mpr hky.le) _

/-- Taking a finite nonempty maximum preserves the continuous difference. -/
theorem diffAt_sup {ι : Type*} {s : Finset ι} (hne : s.Nonempty)
    {f : ι → X → WithBot ℝ} (h : ∀ i ∈ s, DiffAt (f i) v x) :
    DiffAt (fun y ↦ s.sup fun i ↦ f i y) v x := by
  classical
  choose! d hd he using h
  refine ⟨fun y ↦ s.sup' hne (fun i ↦ d i y),?_,?_⟩
  · filter_upwards [(eventually_all_finite s.finite_toSet).mpr hd] with y hy
    exact ContinuousAt.finset_sup'_apply hne hy
  filter_upwards [(eventually_all_finite s.finite_toSet).mpr he] with y hy
  obtain ⟨j,hj,hmax⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ d i y)
  apply le_antisymm
  · refine Finset.sup_le_iff.mpr fun i hi ↦ ?_
    rw [hy i hi]
    exact add_le_add_right (WithBot.coe_le_coe.mpr (Finset.le_sup' (fun k ↦ d k y) hi)) _
  · rw [hmax,← hy j hj]
    exact Finset.le_sup (f := fun i ↦ f i y) hj

end KAWA.CT
