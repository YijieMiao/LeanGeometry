module

public import LeanGeometry.KahlerRicciFlow.TerminalMetric
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic.Linarith

/-!
# Joining half-open evolution intervals

The left limit of the derivative at T is the right derivative of the
restarted function. This yields a derivative through T, including when
only a one-sided derivative is given at zero on each interval.
-/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Topology
variable {T S : ℝ}

/-- Concatenate two functions using the new initial value at T. -/
@[expose] def joinAt {Y : Type*} (T : ℝ) (f g : ℝ → Y) (t : ℝ) : Y :=
  if t < T then f t else g (t - T)

theorem joinAt_left {Y : Type*} (f g : ℝ → Y) {t : ℝ} (h : t < T) :
    joinAt T f g t = f t := ite_eq_left h

theorem joinAt_right {Y : Type*} (f g : ℝ → Y) {t : ℝ} (h : T ≤ t) :
    joinAt T f g t = g (t - T) := ite_eq_right h.not_gt

theorem joinAt_self {Y : Type*} (f g : ℝ → Y) : joinAt T f g T = g 0 := by
  rw [joinAt_right f g le_rfl,sub_self]

theorem joinAt_derivative (hT : 0 < T) (f g a b : ℝ → ℝ)
    (hf : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (a t) (Ico 0 T) t)
    (hg : ∀ t ∈ Ico 0 S, HasDerivWithinAt g (b t) (Ico 0 S) t)
    (hl : Tendsto f (𝓝[<] T) (𝓝 (g 0))) (ha : Tendsto a (𝓝[<] T) (𝓝 (b 0)))
    {t : ℝ} (ht : t ∈ Ico 0 (T+S)) :
    HasDerivWithinAt (joinAt T f g) (joinAt T a b t) (Ico 0 (T+S)) t := by
  have hr (s : ℝ) (hs : s ∈ Ico T (T+S)) :
      HasDerivWithinAt (joinAt T f g) (b (s-T)) (Ico T (T+S)) s := by
    have hm : MapsTo (fun r ↦ r - T) (Ico T (T+S)) (Ico 0 S) :=
      fun r hr ↦ ⟨sub_nonneg.mpr hr.1,by linarith only [hr.2]⟩
    have h₁ : HasDerivWithinAt (fun r ↦ r - T) 1 (Ico T (T+S)) s :=
      ((hasDerivAt_id s).sub_const T).hasDerivWithinAt
    have h₂ := (hg _ (hm hs)).scomp s h₁ hm
    rw [one_smul] at h₂
    exact h₂.congr (fun r h ↦ joinAt_right f g h.1) (joinAt_right f g hs.1)
  rcases lt_trichotomy t T with h|he|h
  · rw [joinAt_left a b h]
    have hh : HasDerivWithinAt (joinAt T f g) (a t) (Ico 0 T) t :=
      (hf t ⟨ht.1,h⟩).congr (fun _ hx ↦ joinAt_left f g hx.2) (joinAt_left f g h)
    apply hh.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)]
      with s hs hs' using ⟨hs.1,hs'⟩
  · subst t
    have hi : Ioo 0 T ∈ 𝓝[<] T := Ioo_mem_nhdsLT hT
    have hd (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt (joinAt T f g) (a s) s := by
      have hh := (hf s ⟨hs.1.le,hs.2⟩).hasDerivAt
        (mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Ico_self)
      refine hh.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hs.2] with r h using joinAt_left f g h
    have hc : ContinuousWithinAt (joinAt T f g) (Iio T) T := by
      unfold ContinuousWithinAt
      rw [joinAt_self]
      exact hl.congr' (by
        filter_upwards [self_mem_nhdsWithin] with r hr using (joinAt_left f g hr).symm)
    have hd' := hasDerivWithinAt_Iic_of_tendsto_deriv
      (show DifferentiableOn ℝ (joinAt T f g) (Ioo 0 T) from
        fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
      (hc.mono Ioo_subset_Iio_self) hi (ha.congr' (by
        filter_upwards [hi] with s hs using (hd s hs).deriv.symm))
    have hd'' := hr T ⟨le_rfl,ht.2⟩
    rw [sub_self] at hd''
    rw [joinAt_self]
    refine (hd'.union hd'').mono ?_
    intro s hs
    rcases le_total s T with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h,hs.2⟩
  · rw [joinAt_right a b h.le]
    apply (hr t ⟨h.le,ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)]
      with s hs hs' using ⟨le_of_lt hs',hs.2⟩

end KAWA
