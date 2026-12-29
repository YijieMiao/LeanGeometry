module

public import OpenFields

/-!
# Translation of the remaining closed time interval

The local induction for Tosatti, KAWA, Theorem 3.11 uses a later time
slice as initial data. Translating the remaining interval to start at
zero preserves both endpoint regularity and the parabolic Lipschitz
constant. The target of the Lipschitz map can be an arbitrary metric space.
-/

public section
noncomputable section
namespace KAWA.OpenDomain

open Set Filter KAWA.Cutoff
open scoped NNReal ContDiff
open DifferentialGeometry.Analysis.Schauder

variable {E F : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {s T R : ℝ≥0} {x : E}
local notation "J" => Icc (0 : ℝ) (T : ℝ)
local notation "Jₛ" => Icc (0 : ℝ) ((T - s : ℝ≥0) : ℝ)

/-- Rebase the closed interval beginning at time `s` to begin at zero. -/
theorem suffix_mapsTo (hs : s < T) : MapsTo (fun t ↦ (s : ℝ) + t) Jₛ J := by
  intro t ht
  have htop := ht.2
  rw [NNReal.coe_sub hs.le] at htop
  exact ⟨add_nonneg s.coe_nonneg ht.1, (le_sub_iff_add_le'.mp htop)⟩

/-- Shift the local extensions themselves to preserve regularity at the
new initial face and at the original terminal face. -/
theorem suffix_smooth [NormedSpace ℝ E] (hs : s < T) {U : Set E} {u : ℝ → E → F}
    (h : LocallySmoothOnProduct J U u) :
    LocallySmoothOnProduct Jₛ U (fun t z ↦ u ((s : ℝ) + t) z) := by
  let A := fun p : ℝ × E ↦ ((s : ℝ) + p.1, p.2)
  have ha : ContDiff ℝ ∞ A :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hm : MapsTo A (Jₛ ×ˢ U) (J ×ˢ U) := fun _ hp ↦ ⟨suffix_mapsTo hs hp.1, hp.2⟩
  intro t z ht hz
  obtain ⟨G,hG,he⟩ := h _ z (suffix_mapsTo hs ht) hz
  have ha' := ha.continuous.continuousWithinAt.tendsto_nhdsWithin hm (x := (t,z))
  exact ⟨G ∘ A, hG.comp (t,z) ha.contDiffAt, ha'.eventually he⟩

/-- A time derivative within the original interval is also the derivative
within the translated interval, with no chain rule factor. -/
theorem suffix_hasDerivWithinAt (hs : s < T) {g : ℝ → F} {v : F} {t : ℝ}
    (h : HasDerivWithinAt g v J ((s : ℝ) + t)) :
    HasDerivWithinAt (fun r ↦ g ((s : ℝ) + r)) v Jₛ t := by
  have hd : HasDerivWithinAt (fun r ↦ (s : ℝ) + r) (1 : ℝ) Jₛ t :=
    ((hasDerivAt_id t).const_add (s : ℝ)).hasDerivWithinAt
  simpa only [one_smul, Function.comp_def] using h.scomp t hd (suffix_mapsTo hs)

/-- Translation into the original cylinder restricted to times from `s`. -/
theorem suffix_cylinder_mapsTo (hs : s < T) :
    MapsTo (fun p : ParabolicPoint E ↦ parabolicPoint ((s : ℝ) + p.time) p.space)
      (cylinder x R (T - s)) {p ∈ cylinder x R T | (s : ℝ) ≤ p.time} :=
  fun _ hp ↦ ⟨⟨suffix_mapsTo hs hp.1, hp.2⟩, le_add_of_nonneg_right hp.1.1⟩

/-- Parabolic distance is invariant under translation in time, so a
Lipschitz bound only on the suffix suffices and its constant is preserved. -/
theorem suffix_lipschitz (hs : s < T) {Y : Type*} [MetricSpace Y] {B : ℝ≥0}
    {f : ParabolicPoint E → Y}
    (h : LipschitzOnWith B f {p ∈ cylinder x R T | (s : ℝ) ≤ p.time}) :
    LipschitzOnWith B (fun p ↦ f (parabolicPoint ((s : ℝ) + p.time) p.space))
      (cylinder x R (T - s)) := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
  have ht := h.dist_le_mul _ (suffix_cylinder_mapsTo hs hp) _ (suffix_cylinder_mapsTo hs hq)
  rw [dist_parabolicPoint,add_sub_add_left_eq_sub,
    ← dist_parabolicPoint p.time q.time,parabolicPoint_time_space,parabolicPoint_time_space] at ht
  exact ht

end KAWA.OpenDomain
