module

public import LeanGeometry.KahlerRicciFlow.PotentialDomain
import all LeanGeometry.KahlerRicciFlow.PotentialDomain
import Mathlib.Topology.UnitInterval

/-!
# Time translations on the closed potential domain

A source may be shifted to the left with constant terminal extension.
A potential with zero initial time derivative can be shifted to the right
with zero extension. The latter condition is used at the joining time,
where both one-sided time derivatives must agree. The shift acts on the
spatial jets and their measured Levi entries at the same time.
-/

public section
namespace KAWA

open Filter Set LeanGeometry
open scoped Topology BoundedContinuousFunction
noncomputable section

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1500000

local notation "J" => Icc (0 : ℝ) 1
local notation "clip" => (projIcc (0 : ℝ) 1 zero_le_one)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {α : ℝ}
local notation "D" => (potentialDomain s e K U α)
local notation "G" => (chartForcing s e K α)
local notation "H" => (chartPieces s K α)
local notation "Q" => JetPoints s U
local notation "P" => ChartPoints s K
local notation "B(" u ")" => (Prod.snd (Prod.snd (Prod.snd (Prod.snd (Subtype.val u)))))

private def movePoint {Y : Type*} {A : Set Y} (σ : ↥J → ↥J)
    (p : ↥(J ×ˢ A)) : ↥(J ×ˢ A) :=
  let t := σ ⟨p.val.1, p.property.1⟩
  ⟨(t.val, p.val.2), t.property, p.property.2⟩

private theorem shifted_quotient {Y : Type*} [MetricSpace Y] {A : Set Y}
    (hα : 0 < α) (σ : ↥J → ↥J)
    (hσ : ∀ t r, |(σ t).val - (σ r).val| ≤ |t.val - r.val|)
    (g : ↥(J ×ˢ A) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ p q, ‖(g p - g q) / (dist p.val.2 q.val.2 ^ 2 +
      |p.val.1 - q.val.1|) ^ (α / 2)‖ ≤ C)
    (p q : ↥(J ×ˢ A)) :
    ‖(g (movePoint σ p) - g (movePoint σ q)) /
      (dist p.val.2 q.val.2 ^ 2 + |p.val.1 - q.val.1|) ^ (α / 2)‖ ≤ C := by
  let y := movePoint σ p
  let z := movePoint σ q
  by_cases he : y = z
  · change ‖(g y - g z) / _‖ ≤ C
    rw [he, sub_self, zero_div, norm_zero]
    exact hC
  have hp : 0 < dist y.val.2 z.val.2 ^ 2 + |y.val.1 - z.val.1| := by
    by_contra! h
    have h₁ : y.val.2 = z.val.2 :=
      dist_eq_zero.mp (by nlinarith [abs_nonneg (y.val.1 - z.val.1)])
    have h₂ : y.val.1 = z.val.1 :=
      sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [sq_nonneg (dist y.val.2 z.val.2)]))
    exact he (Subtype.ext (Prod.ext h₂ h₁))
  have hd : dist y.val.2 z.val.2 ^ 2 + |y.val.1 - z.val.1| ≤
      dist p.val.2 q.val.2 ^ 2 + |p.val.1 - q.val.1| :=
    add_le_add le_rfl (hσ ⟨_, p.property.1⟩ ⟨_, q.property.1⟩)
  apply le_trans _ (hg y z)
  rw [norm_div, norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (hp.le.trans hd) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos hp _)
    (Real.rpow_le_rpow hp.le hd (half_pos hα).le)

private theorem shift_forcing (hα : 0 < α) (σ : ↥J → ↥J)
    (hσ : ∀ t r, |(σ t).val - (σ r).val| ≤ |t.val - r.val|) (f : ↥G) :
    ∃ g : ↥G, ∀ x t, g.val.1 (x,t) = f.val.1 (x,σ t) := by
  have hf := (holderGraph.norm_le_iff f (norm_nonneg f)).mp le_rfl
  suffices ∃ g : ↥G, ∀ p : X × ↥J, g.val.1 p = f.val.1 (p.1,σ p.2) by
    obtain ⟨g, hg⟩ := this
    exact ⟨g, fun x t => hg (x,t)⟩
  unfold chartForcing
  apply holderGraph.exists_of_bound (C := ‖f‖) _ (fun _ => hf.1 _)
  rintro ⟨i,p,q⟩
  exact shifted_quotient hα σ hσ
    (fun r : ↥(J ×ˢ K i) => f.val.1 ((e i).val.symm r.val.2, ⟨_, r.property.1⟩))
    (norm_nonneg f) (fun x y => hf.2 ⟨i,x,y⟩) p q

omit [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] in
private theorem shift_pieces (hα : 0 < α) (σ : ↥J → ↥J)
    (hσ : ∀ t r, |(σ t).val - (σ r).val| ≤ |t.val - r.val|) (f : ↥H) :
    ∃ g : ↥H, ∀ p : P, g.val.1 p = f.val.1 ⟨p.1,movePoint σ p.2⟩ := by
  have hf := (holderGraph.norm_le_iff f (norm_nonneg f)).mp le_rfl
  unfold chartPieces
  apply holderGraph.exists_of_bound (C := ‖f‖) _ (fun _ => hf.1 _)
  rintro ⟨i,p,q⟩
  exact shifted_quotient hα σ hσ (fun r : ↥(J ×ˢ K i) => f.val.1 ⟨i,r⟩)
    (norm_nonneg f) (fun x y => hf.2 ⟨i,x,y⟩) p q

/-- Translate a forcing toward the initial face and keep the terminal
value when the translated time passes the end of the interval. -/
theorem forcing_left_shift (hα : 0 < α) (a : ↥J) (f : ↥G) :
    ∃ g : ↥G, ∀ x (t : ↥J), g.val.1 (x,t) = f.val.1 (x,clip (t.val + a.val)) := by
  refine shift_forcing hα (fun t => clip (t.val + a.val)) ?_ f
  intro t r
  simpa only [add_sub_add_right_eq_sub] using
    (abs_projIcc_sub_projIcc (c := t.val + a.val) (d := r.val + a.val)
      (zero_le_one : (0 : ℝ) ≤ 1))

private theorem extend_deriv (v w : ↥J → ℝ)
    (hd : ∀ s : ↥J, HasDerivWithinAt (fun r => v (clip r)) (w s) J s.val)
    (hz : w (clip 0) = 0) {b : ℝ} (hb : b ≤ 1) :
    HasDerivWithinAt (fun r => v (clip r)) (w (clip b)) (Iic 1) b := by
  have hc (s : ℝ) (hs : s ≤ 0) : clip s = clip 0 :=
    (projIcc_of_le_left zero_le_one hs).trans (projIcc_of_le_left zero_le_one le_rfl).symm
  rcases lt_trichotomy b 0 with h | h | h
  · rw [hc b h.le, hz]
    apply HasDerivAt.hasDerivWithinAt
    apply (hasDerivAt_const b (v (clip 0))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    exact congrArg v (hc y hy.le)
  · subst b
    have hl : HasDerivWithinAt (fun r => v (clip r)) (w (clip 0)) (Iic 0) 0 := by
      rw [hz]
      exact (hasDerivWithinAt_const _ _ (v (clip 0))).congr
        (fun y hy => congrArg v (hc y hy)) rfl
    rw [projIcc_of_mem _ (show (0 : ℝ) ∈ J by simp)] at hl ⊢
    apply (hl.union (hd ⟨0, by simp⟩)).mono
    intro y hy
    exact (le_total y 0).imp_right fun h => ⟨h, hy⟩
  · rw [projIcc_of_mem _ (show b ∈ J from ⟨h.le,hb⟩)]
    apply (hd ⟨b,h.le,hb⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)]
      with y hy hy' using ⟨hy'.le,hy⟩

private def delay (a t : ↥J) : ↥J := clip (t.val - a.val)

private theorem delay_cont (a : ↥J) : Continuous (delay a) :=
  continuous_projIcc.comp (continuous_subtype_val.sub continuous_const)

omit [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] in
private def delayField {E : Type*} [NormedAddCommGroup E]
    (a : ↥J) (v : JetField s U E) : JetField s U E :=
  v.compContinuous ⟨fun p => ⟨p.1, delay a p.2.1, p.2.2⟩, continuous_sigma_iff.mpr fun _ =>
    continuous_sigmaMk.comp (((delay_cont a).comp continuous_fst).prodMk continuous_snd)⟩

omit [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] in
private theorem delay_slice {E : Type*} [NormedAddCommGroup E]
    (a : ↥J) (v : JetField s U E) (i : ↥s) (t : ↥J) :
    jetSlice (delayField a v) i t = jetSlice v i (delay a t) := by
  funext z
  unfold jetSlice
  split <;> rfl


private theorem delayed_time (a : ↥J) (v w w' : ↥J → ℝ)
    (hw : ∀ t, w' t = w (delay a t))
    (hv : v (clip 0) = 0 ∧ ∀ t : ↥J,
      HasDerivWithinAt (fun r => v (clip r)) (w t) J t.val)
    (h0 : w ⟨0,by simp⟩ = 0) :
    v (delay a (clip 0)) = 0 ∧ ∀ t : ↥J,
      HasDerivWithinAt (fun r => v (delay a (clip r))) (w' t) J t.val := by
  have e0 := projIcc_of_le_left (zero_le_one : (0 : ℝ) ≤ 1) le_rfl
  constructor
  · have he : delay a (clip 0) = clip 0 := by
      rw [delay, e0]
      exact projIcc_of_le_left _ (sub_nonpos.mpr a.property.1)
    rw [he]
    exact hv.1
  intro t
  have hz : w (clip 0) = 0 := (congrArg w e0).trans h0
  have h := extend_deriv v w hv.2 hz (b := t.val - a.val)
    ((sub_le_self _ a.property.1).trans t.property.2)
  have hi : HasDerivWithinAt (fun r : ℝ => r - a.val) 1 J t.val :=
    ((hasDerivAt_id' t.val).sub_const a.val).hasDerivWithinAt
  have hd := h.comp t.val hi (fun _ hy => (sub_le_self _ a.property.1).trans hy.2)
  rw [mul_one] at hd
  rw [hw]
  refine hd.congr ?_ ?_
  · intro r hr
    rw [projIcc_of_mem _ hr]
    rfl
  · rw [projIcc_of_mem _ t.property]
    rfl

/-- Delay the potential and all of its derivative data. At the joining
time the derivative from the left is zero by the constant extension and
the derivative from the right is zero by the initial compatibility. -/
theorem potential_right_shift (hα : 0 < α) (a : ↥J) (u : ↥D)
    (h0 : ∀ x, u.val.2.1.val.1 (x,(⟨0,by simp⟩ : ↥J)) = 0) :
    ∃ v : ↥D, ∀ x (t : ↥J), v.val.1 (x,t) = u.val.1 (x,clip (t.val - a.val)) ∧
      v.val.2.1.val.1 (x,t) = u.val.2.1.val.1 (x,clip (t.val - a.val)) := by
  have hσ (t r : ↥J) : |(delay a t).val - (delay a r).val| ≤ |t.val - r.val| := by
    simpa only [delay, sub_sub_sub_cancel_right] using
      (abs_projIcc_sub_projIcc (c := t.val - a.val) (d := r.val - a.val)
        (zero_le_one : (0 : ℝ) ≤ 1))
  obtain ⟨w,hw⟩ := shift_forcing hα _ hσ u.val.2.1
  choose m hm using fun i j => shift_pieces hα _ hσ (B(u) i j).1
  choose k hk using fun i j => shift_pieces hα _ hσ (B(u) i j).2
  let z := u.val.1.compContinuous
    (⟨fun p => (p.1, delay a p.2), continuous_fst.prodMk ((delay_cont a).comp continuous_snd)⟩ :
      C(X × ↥J, X × ↥J))
  let q : PotentialData s e K U α :=
    (z, w, delayField a u.val.2.2.1, delayField a u.val.2.2.2.1, fun i j => (m i j,k i j))
  have hq : q ∈ D := by
    refine ⟨fun x => ?_, fun i t y hy => ?_, fun p i j => ?_⟩
    · exact delayed_time a (fun t => u.val.1 (x,t)) (fun t => u.val.2.1.val.1 (x,t))
        (fun t => w.val.1 (x,t)) (hw x) (u.property.1 x) (h0 x)
    · exact u.property.2.1 i (delay a t) y hy
    · have hp := u.property.2.2 ⟨p.1,movePoint (delay a) p.2⟩ i j
      exact ⟨(hm i j p).trans hp.1, (hk i j p).trans hp.2⟩
  exact ⟨⟨q,hq⟩, fun x t => ⟨rfl, hw x t⟩⟩

end
end KAWA
