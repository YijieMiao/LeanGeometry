module

public import LeanWorkspace.KAWA.HolderShift
public import LeanWorkspace.KAWA.InitialJets
import all LeanWorkspace.KAWA.InitialJets
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

/-!
# Parabolic translation of the actual residual in KAWA §3.3

The residual is smooth beyond the fixed endpoint and has vanishing
time jets at zero. For each mixed derivative, translation gives a
supremum error at most C ε and a parabolic Hölder error at most
2 C ε^(1−α). We prove this in every compact subchart, then sum over
a fixed finite cover. No completeness or equivalence to the intrinsic
parallel-transport expression is assumed.
-/

public section
namespace KAWA
open Filter Set
open scoped ContDiff Topology ENNReal NNReal Manifold

local notation "J" => Icc (0 : ℝ) 1

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ε α : ℝ} {k : ℕ}

private theorem shift_mem {t : ℝ} (hε : 0 ≤ ε) (ht : t ∈ J) : max (t - ε) 0 ∈ J :=
  ⟨le_max_right _ _, max_le ((sub_le_self _ hε).trans ht.2) zero_le_one⟩

private theorem shift_deriv {g : ℝ → F} (hg : DifferentiableOn ℝ g J)
    (h0 : g 0 = 0) (h1 : derivWithin g J 0 = 0) (hε : 0 ≤ ε) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (rightTimeShift ε g) (rightTimeShift ε (derivWithin g J) t) J t := by
  have hl (h : t ≤ ε) : HasDerivWithinAt (rightTimeShift ε g)
      (rightTimeShift ε (derivWithin g J) t) (J ∩ Iic ε) t := by
    rw [rightTimeShift_clamp h1, max_eq_right (sub_nonpos.mpr h), h1]
    exact (hasDerivWithinAt_const _ _ _).congr (fun _ hs ↦ ite_eq_left hs.2) (ite_eq_left h)
  have hr (h : ε ≤ t) : HasDerivWithinAt (rightTimeShift ε g)
      (rightTimeShift ε (derivWithin g J) t) (J ∩ Ici ε) t := by
    have hm : MapsTo (fun s ↦ s - ε) (J ∩ Ici ε) J :=
      fun _ hs ↦ ⟨sub_nonneg.mpr hs.2, (sub_le_self _ hε).trans hs.1.2⟩
    have hd := (hg _ (hm ⟨ht,h⟩)).hasDerivWithinAt.scomp t
      ((hasDerivAt_id' t).sub_const ε).hasDerivWithinAt hm
    rw [one_smul] at hd
    rw [rightTimeShift_clamp h1, max_eq_left (sub_nonneg.mpr h)]
    have he (s : ℝ) (hs : ε ≤ s) : rightTimeShift ε g s = g (s-ε) := by
      rw [rightTimeShift_clamp h0, max_eq_left (sub_nonneg.mpr hs)]
    exact hd.congr (fun s hs ↦ he s hs.2) (he t h)
  rcases lt_trichotomy t ε with h | h | h
  · exact (hasDerivWithinAt_inter (Iic_mem_nhds h)).mp (hl h.le)
  · simpa only [← inter_union_distrib_left, Iic_union_Ici, inter_univ] using
      (hl h.le).union (hr h.ge)
  · exact (hasDerivWithinAt_inter (Ici_mem_nhds h)).mp (hr h.le)

section Time
variable {f : ℝ → F}

private theorem shifted_jet (hf : ContDiffOn ℝ ∞ f J)
    (h0 : ∀ j ≤ k, iteratedDerivWithin j f J 0 = 0) (hε : 0 ≤ ε)
    (j : ℕ) (hj : j ≤ k) (t : ℝ) (ht : t ∈ J) :
    iteratedDerivWithin j (rightTimeShift ε f) J t =
      rightTimeShift ε (iteratedDerivWithin j f J) t ∧
    iteratedDerivWithin j (rightTimeShift ε f - f) J t =
      rightTimeShift ε (iteratedDerivWithin j f J) t - iteratedDerivWithin j f J t := by
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  induction j generalizing t with
  | zero => simp only [iteratedDerivWithin_zero, Pi.sub_apply, and_self]
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    have hd := (hf.of_le (m := ↑(j+1)) (by simp)).differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr j.lt_succ_self) hu
    have h := shift_deriv hd (h0 j hj') (by rw [← iteratedDerivWithin_succ]; exact h0 _ hj)
      hε ht
    simp only [iteratedDerivWithin_succ]
    exact ⟨(h.congr (fun s hs ↦ (ih hj' s hs).1) (ih hj' t ht).1).derivWithin (hu t ht),
      ((h.sub (hd t ht).hasDerivWithinAt).congr (fun s hs ↦ (ih hj' s hs).2)
        (ih hj' t ht).2).derivWithin (hu t ht)⟩

/-- Zero extension and translation of a smooth function whose first k jets
(including order zero) vanish is genuinely C^k, even across the joining time. -/
theorem contDiffOn_rightTimeShift (hf : ContDiffOn ℝ ∞ f J)
    (h0 : ∀ j ≤ k, iteratedDerivWithin j f J 0 = 0) (hε : 0 ≤ ε) :
    ContDiffOn ℝ k (rightTimeShift ε f) J := by
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hu]
  constructor
  · intro j hj
    have h := hf.continuousOn_iteratedDerivWithin (m := j) (by simp) hu
    refine (h.comp (f := fun t ↦ max (t - ε) 0)
      ((continuous_id.sub continuous_const).max continuous_const).continuousOn
      (fun _ ht ↦ shift_mem hε ht)).congr ?_
    intro t ht
    exact (shifted_jet hf h0 hε j hj t ht).1.trans (rightTimeShift_clamp (h0 j hj) _ _)
  intro j hj t ht
  have hd := (hf.of_le (m := ↑(j+1)) (by simp)).differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr j.lt_succ_self) hu
  have h := shift_deriv hd (h0 j hj.le)
    (by rw [← iteratedDerivWithin_succ]; exact h0 _ hj) hε ht
  exact (h.congr (fun s hs ↦ (shifted_jet hf h0 hε j hj.le s hs).1)
    (shifted_jet hf h0 hε j hj.le t ht).1).differentiableWithinAt

end Time

/-- Spatial Fréchet derivatives of one-sided temporal derivatives in a chart. -/
@[expose] noncomputable def chartMixed (i j : ℕ) (f : ℝ → E → F) (p : ℝ × E) :
    E [×i]→L[ℝ] F :=
  iteratedFDeriv ℝ i (fun z ↦ iteratedDerivWithin j (fun s ↦ f s z) J p.1) p.2


/-- The zero-filled right shift in time, with no uniform structure required on space. -/
@[expose] noncomputable def chartShift {Y : Type*} (ε : ℝ) (f : ℝ → Y → F) (t : ℝ) (z : Y) : F :=
  rightTimeShift ε (fun s ↦ f s z) t

section Space
variable {U K : Set E} {f : ℝ → E → F}

/-- Both the shifted field and the error have genuine one-sided derivatives
in time, and the resulting spatial slices are smooth on the original open set. -/
theorem LocallySmoothOnProduct.shift_regularity (hf : LocallySmoothOnProduct J U f)
    (hU : IsOpen U) (h0 : ∀ j ≤ k, ∀ z ∈ U, iteratedDerivWithin j (fun t ↦ f t z) J 0 = 0)
    (hε : 0 ≤ ε) :
    (∀ z ∈ U, ContDiffOn ℝ k (fun t ↦ chartShift ε f t z) J ∧
      ContDiffOn ℝ k (fun t ↦ (chartShift ε f - f) t z) J) ∧
    ∀ j ≤ k, ∀ t ∈ J,
      ContDiffOn ℝ ∞ (fun z ↦ iteratedDerivWithin j (fun s ↦ chartShift ε f s z) J t) U ∧
      ContDiffOn ℝ ∞ (fun z ↦ iteratedDerivWithin j (fun s ↦ (chartShift ε f - f) s z) J t) U := by
  constructor
  · intro z hz
    have h := contDiffOn_rightTimeShift (timeSmooth hf hz) (fun j hj ↦ h0 j hj z hz) hε
    exact ⟨h, h.sub ((timeSmooth hf hz).of_le (by simp))⟩
  intro j hj t ht
  have h := hf.iteratedDerivWithin_time (uniqueDiffOn_Icc zero_lt_one) j
  have h' := h.contDiffOn_slice hU (shift_mem hε ht)
  constructor
  · refine h'.congr ?_
    intro z hz
    exact (shifted_jet (timeSmooth hf hz) (fun m hm ↦ h0 m hm z hz) hε j hj t ht).1.trans
      (rightTimeShift_clamp (h0 j hj z hz) _ _)
  · refine (h'.sub (h.contDiffOn_slice hU ht)).congr ?_
    intro z hz
    change iteratedDerivWithin j ((fun t ↦ chartShift ε f t z) - fun t ↦ f t z) J t = _
    exact (shifted_jet (timeSmooth hf hz) (fun m hm ↦ h0 m hm z hz) hε j hj t ht).2.trans
      (congrArg (· - _) (rightTimeShift_clamp (h0 j hj z hz) _ _))

/-- The translation identity for every mixed derivative, including at t = ε. -/
theorem LocallySmoothOnProduct.chartMixed_shift (hf : LocallySmoothOnProduct J U f)
    (hU : IsOpen U) (h0 : ∀ j ≤ k, ∀ z ∈ U, iteratedDerivWithin j (fun t ↦ f t z) J 0 = 0)
    (hε : 0 ≤ ε) (i j : ℕ) (hj : j ≤ k) {p : ℝ × E} (hp : p ∈ J ×ˢ U) :
    chartMixed i j (chartShift ε f) p = chartMixed i j f (max (p.1 - ε) 0,p.2) ∧
      chartMixed i j (chartShift ε f - f) p =
        chartMixed i j f (max (p.1 - ε) 0,p.2) - chartMixed i j f p := by
  let A := fun (g : ℝ → E → F) (t : ℝ) z ↦ iteratedDerivWithin j (fun s ↦ g s z) J t
  let r := max (p.1 - ε) 0
  have he (z : E) (hz : z ∈ U) : A (chartShift ε f) p.1 z = A f r z ∧
      A (chartShift ε f - f) p.1 z = (A f r - A f p.1) z := by
    have h := shifted_jet (timeSmooth hf hz) (fun m hm ↦ h0 m hm z hz) hε j hj p.1 hp.1
    rw [rightTimeShift_clamp (h0 j hj z hz)] at h
    exact h
  have hs : A (chartShift ε f) p.1 =ᶠ[𝓝 p.2] A f r :=
    (hU.eventually_mem hp.2).mono fun z hz ↦ (he z hz).1
  have hd : A (chartShift ε f - f) p.1 =ᶠ[𝓝 p.2] A f r - A f p.1 :=
    (hU.eventually_mem hp.2).mono fun z hz ↦ (he z hz).2
  have hc {t : ℝ} (ht : t ∈ J) : ContDiffAt ℝ (↑i) (A f t) p.2 :=
    (hU.contDiffOn_iff.mp ((hf.iteratedDerivWithin_time (uniqueDiffOn_Icc zero_lt_one) j).contDiffOn_slice hU ht) hp.2).of_le (by simp)
  exact ⟨(hs.iteratedFDeriv ℝ i).eq_of_nhds, (hd.iteratedFDeriv ℝ i).eq_of_nhds.trans
    (iteratedFDeriv_sub_apply (hc (shift_mem hε hp.1)) (hc hp.1))⟩

private theorem mixed_lipschitz (hf : LocallySmoothOnProduct J U f)
    (hU : IsOpen U) (hK : IsCompact K) (hu : K ⊆ U) (i j : ℕ) :
    ∃ C, LipschitzOnWith C (chartMixed i j f) (J ×ˢ K) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_Icc.prod hK)
  intro p hp
  obtain ⟨G,hG,he⟩ := ((hf.iteratedDerivWithin_time (uniqueDiffOn_Icc zero_lt_one) j).iteratedFDeriv_space hU i) p.1 p.2 hp.1 (hu hp.2)
  obtain ⟨C,s,hs,hL⟩ := (hG.of_le (m := 1) (by simp)).exists_lipschitzOnWith
  refine ⟨C,s ∩ {q | chartMixed i j f q = G q},inter_mem (mem_nhdsWithin_of_mem_nhds hs)
    (he.filter_mono (nhdsWithin_mono _ (prod_mono_right hu))),?_⟩
  intro x hx y hy
  rw [show chartMixed i j f x = G x from hx.2,show chartMixed i j f y = G y from hy.2]
  exact hL hx.1 hy.1

end Space

section Estimates

variable {K : Set E} {A B : ℝ × E → F} {C : ℝ≥0} {p q : ℝ × E}

private noncomputable def delay (ε : ℝ) (p : ℝ × E) : ℝ × E :=
  (max (p.1 - ε) 0,p.2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem delay_mem (hε : 0 ≤ ε) (hp : p ∈ J ×ˢ K) : delay ε p ∈ J ×ˢ K :=
  ⟨shift_mem hε hp.1,hp.2⟩

omit [NormedSpace ℝ E] in
private theorem delay_dist (ε : ℝ) (p q : ℝ × E) :
    dist (delay ε p) (delay ε q) ≤ dist p q := by
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le_max (by
    simpa only [delay,sub_sub_sub_cancel_right] using
      abs_max_sub_max_le_abs (p.1 - ε) (q.1 - ε) 0) le_rfl

omit [NormedSpace ℝ E] in
private theorem delay_dist_self (hε : 0 ≤ ε) (hp : p ∈ J ×ˢ K) :
    dist (delay ε p) p ≤ ε := by
  have h := abs_max_sub_max_le_abs (p.1-ε) p.1 0
  rw [max_eq_left hp.1.1, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg hε] at h
  rw [Prod.dist_eq, Real.dist_eq]
  exact max_le h (by simpa only [delay,dist_self] using hε)

omit [NormedSpace ℝ E] in
private theorem product_parabolic (hα : 0 < α) (hp : p ∈ J ×ˢ K) (hq : q ∈ J ×ˢ K) :
    dist p q ^ α ≤ (dist p.2 q.2 ^ 2 + |p.1 - q.1|) ^ (α / 2) := by
  have h : |p.1 - q.1| ≤ 1 := abs_sub_le_iff.mpr
    ⟨by linarith [hp.1.2,hq.1.1],by linarith [hq.1.2,hp.1.1]⟩
  have hd : dist p q ^ 2 ≤ dist p.2 q.2 ^ 2 + |p.1 - q.1| := by
    rw [Prod.dist_eq,Real.dist_eq]
    rcases le_total |p.1 - q.1| (dist p.2 q.2) with he | he
    · rw [max_eq_right he]
      exact le_add_of_nonneg_right (abs_nonneg _)
    rw [max_eq_left he, sq]
    exact (mul_le_of_le_one_right (abs_nonneg _) h).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  refine le_trans ?_ (Real.rpow_le_rpow (sq_nonneg _) hd (half_pos hα).le)
  rw [← Real.rpow_natCast, ← Real.rpow_mul dist_nonneg,
    show ((2 : ℕ) : ℝ) * (α / 2) = α by norm_num; ring]

private theorem interpolate_increment {r δ D L : ℝ} (hr : 0 ≤ r)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hα : 0 < α) (hα' : α < 1)
    (hs : D ≤ L * r) (hb : D ≤ L * δ) :
    D ≤ L * δ ^ (1 - α) * r ^ α := by
  have ht := (sub_pos.mpr hα').le
  have hpow {x : ℝ} (hx : 0 ≤ x) : x = x ^ (1 - α) * x ^ α := by
    rw [← Real.rpow_add_of_nonneg hx ht hα.le, sub_add_cancel, Real.rpow_one]
  rcases le_total r δ with h | h
  · rw [hpow hr, ← mul_assoc] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr h ht) hL)
      (Real.rpow_nonneg hr _))
  rw [hpow hδ, ← mul_assoc] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ h hα.le)
    (mul_nonneg hL (Real.rpow_nonneg hδ _)))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem delay_uniform (hA : LipschitzOnWith C A (J ×ˢ K))
    (hε : 0 ≤ ε) (hp : p ∈ J ×ˢ K) : ‖A (delay ε p) - A p‖ ≤ C * ε := by
  rw [← dist_eq_norm_sub]
  exact (hA.dist_le_mul _ (delay_mem hε hp) _ hp).trans
    (mul_le_mul_of_nonneg_left (delay_dist_self hε hp) C.coe_nonneg)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem delay_increment (hA : LipschitzOnWith C A (J ×ˢ K))
    (hα : 0 < α) (hα' : α < 1) (hε : 0 ≤ ε) (hp : p ∈ J ×ˢ K) (hq : q ∈ J ×ˢ K) :
    ‖(A (delay ε p) - A p) - (A (delay ε q) - A q)‖ ≤
      2 * (C : ℝ) * ε ^ (1 - α) * (dist p.2 q.2 ^ 2 + |p.1 - q.1|) ^ (α / 2) := by
  have hL := mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) C.coe_nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (product_parabolic hα hp hq)
    (mul_nonneg hL (Real.rpow_nonneg hε _)))
  apply interpolate_increment dist_nonneg hε hL hα hα'
  · rw [sub_sub_sub_comm, mul_assoc, two_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [← dist_eq_norm_sub]
      exact (hA.dist_le_mul _ (delay_mem hε hp) _ (delay_mem hε hq)).trans
        (mul_le_mul_of_nonneg_left (delay_dist ε p q) C.coe_nonneg)
    · rw [← dist_eq_norm_sub]
      exact hA.dist_le_mul _ hp _ hq
  rw [mul_assoc,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (delay_uniform hA hε hp) (delay_uniform hA hε hq))

end Estimates

/-- Supremum of a tensor field, with the parabolic Hölder quotient added at
top order. We allow all pairs, including those with just one coordinate equal.
The diagonal contributes zero. The extended range records divergence. -/
@[expose] noncomputable def chartDerivativeSize (K : Set E) (α : ℝ) (top : Bool)
    (A : ℝ × E → F) : ℝ≥0∞ :=
  (⨆ p : J ×ˢ K, ENNReal.ofReal ‖A p‖) +
    if top then
      ⨆ p : J ×ˢ K, ⨆ q : J ×ˢ K, ENNReal.ofReal (‖A p - A q‖ /
        (dist p.val.2 q.val.2 ^ 2 + |p.val.1 - q.val.1|) ^ (α / 2))
    else 0

/-- Chart version of the expression preceding (3.6), using the ambient
norm in the chosen chart and spatial Fréchet derivatives there. -/
@[expose] noncomputable def chartParabolicSize (K : Set E) (k : ℕ) (α : ℝ)
    (f : ℝ → E → F) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
    if i + 2*j ≤ k then chartDerivativeSize K α (decide (i + 2*j = k)) (chartMixed i j f)
    else 0

section Size
variable {K : Set E} {A : ℝ × E → F} {C : ℝ≥0}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem derivativeSize_bound (top : Bool) {M D : ℝ}
    (hM : ∀ p ∈ J ×ˢ K, ‖A p‖ ≤ M)
    (hD : ∀ p ∈ J ×ˢ K, ∀ q ∈ J ×ˢ K, ‖A p - A q‖ ≤
      D * (dist p.2 q.2 ^ 2 + |p.1 - q.1|) ^ (α / 2)) :
    chartDerivativeSize K α top A ≤ ENNReal.ofReal M + ENNReal.ofReal D := by
  refine add_le_add (iSup_le fun p ↦ ENNReal.ofReal_le_ofReal (hM _ p.property)) ?_
  split
  · refine iSup_le fun p ↦ iSup_le fun q ↦ ?_
    have h : 0 ≤ (dist p.val.2 q.val.2 ^ 2 + |p.val.1 - q.val.1|) ^ (α / 2) :=
      Real.rpow_nonneg (add_nonneg (sq_nonneg _) (abs_nonneg _)) _
    rcases h.eq_or_lt with he | he
    · rw [← he,div_zero,ENNReal.ofReal_zero]
      exact zero_le
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ he).mpr (hD _ p.property _ q.property))
  exact zero_le

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem derivativeSize_finite (hK : IsCompact K) (hA : LipschitzOnWith C A (J ×ˢ K))
    (hα : 0 < α) (hα' : α < 1) (top : Bool) : chartDerivativeSize K α top A < ⊤ := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hA.continuousOn
  let D := max (C : ℝ) (M + M)
  have hD : 0 ≤ D := C.coe_nonneg.trans (le_max_left _ _)
  refine lt_of_le_of_lt (derivativeSize_bound (D := D) top hM ?_)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩)
  intro p hp q hq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (product_parabolic hα hp hq) hD)
  have h₁ := (hA.dist_le_mul p hp q hq).trans
    (mul_le_mul_of_nonneg_right (show (C : ℝ) ≤ D from le_max_left _ _) dist_nonneg)
  rw [dist_eq_norm_sub] at h₁
  have h₂ := (norm_sub_le _ _).trans ((add_le_add (hM _ hp) (hM _ hq)).trans
    (show M + M ≤ D from le_max_right _ _))
  simpa only [Real.one_rpow, mul_one] using
    interpolate_increment dist_nonneg zero_le_one hD hα hα' h₁
      (by simpa only [mul_one] using h₂)

private theorem small_power (L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (L * ε ^ δ)) (𝓝[>] 0) (𝓝 0) := by
  have hc := (Real.continuous_rpow_const hδ.le).const_mul L
  have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (hc.tendsto 0)
  simpa only [Real.zero_rpow hδ.ne', mul_zero, ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal ht

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem derivativeSize_delay (hA : LipschitzOnWith C A (J ×ˢ K))
    (hα : 0 < α) (hα' : α < 1) (top : Bool) {B : ℝ → ℝ × E → F}
    (hB : ∀ ε, 0 ≤ ε → ∀ p ∈ J ×ˢ K, B ε p = A (delay ε p) - A p) :
    Tendsto (fun ε ↦ chartDerivativeSize K α top (B ε)) (𝓝[>] 0) (𝓝 0) := by
  have ht := (small_power (C : ℝ) zero_lt_one).add
    (small_power (2 * (C : ℝ)) (sub_pos.mpr hα'))
  simp only [Real.rpow_one,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have hε : 0 ≤ ε := le_of_lt he
  apply derivativeSize_bound
  · intro p hp
    rw [hB ε hε p hp]
    exact delay_uniform hA hε hp
  intro p hp q hq
  rw [hB ε hε p hp,hB ε hε q hq]
  exact delay_increment hA hα hα' hε hp hq

end Size

section Chart
variable {U K : Set E} {f : ℝ → E → F}

private theorem parabolicSize_finite (hK : IsCompact K)
    (h : ∀ i j : ℕ, i + 2*j ≤ k → ∃ C, LipschitzOnWith C (chartMixed i j f) (J ×ˢ K))
    (hα : 0 < α) (hα' : α < 1) : chartParabolicSize K k α f < ⊤ := by
  apply ENNReal.sum_lt_top.mpr
  intro i _
  apply ENNReal.sum_lt_top.mpr
  intro j _
  split
  · rename_i hij
    obtain ⟨C,hC⟩ := h i j hij
    exact derivativeSize_finite hK hC hα hα' _
  exact ENNReal.zero_lt_top

/-- Finiteness on compact spatial subsets for the original field and every
nonnegative delay. No convexity of the compact subset is needed. -/
theorem LocallySmoothOnProduct.chartParabolicSize_finite (hf : LocallySmoothOnProduct J U f)
    (hU : IsOpen U) (hK : IsCompact K) (hu : K ⊆ U)
    (h0 : ∀ j ≤ k / 2, ∀ z ∈ U, iteratedDerivWithin j (fun t ↦ f t z) J 0 = 0)
    (hα : 0 < α) (hα' : α < 1) :
    chartParabolicSize K k α f < ⊤ ∧
      ∀ ε, 0 ≤ ε → chartParabolicSize K k α (chartShift ε f) < ⊤ := by
  refine ⟨parabolicSize_finite hK (fun i j _ ↦ mixed_lipschitz hf hU hK hu i j) hα hα',?_⟩
  intro ε hε
  refine parabolicSize_finite hK ?_ hα hα'
  intro i j hij
  obtain ⟨C,hC⟩ := mixed_lipschitz hf hU hK hu i j
  have he := fun p (hp : p ∈ J ×ˢ K) ↦
    (hf.chartMixed_shift hU h0 hε i j (by omega) (prod_mono_right hu hp)).1
  refine ⟨C,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro p hp q hq
  rw [he p hp, he q hq]
  exact (hC.dist_le_mul _ (delay_mem hε hp) _ (delay_mem hε hq)).trans
    (mul_le_mul_of_nonneg_left (delay_dist ε p q) C.coe_nonneg)

private theorem tendsto_sum_zero {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ≥0∞}
    (hg : ∀ i ∈ s, Tendsto (g i) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ ∑ i ∈ s, g i ε) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum (a := fun _ ↦ 0) s hg

/-- The compact-chart form of (3.7) at every parabolic order k. -/
theorem LocallySmoothOnProduct.chartParabolicSize_shift_tendsto (hf : LocallySmoothOnProduct J U f)
    (hU : IsOpen U) (hK : IsCompact K) (hu : K ⊆ U)
    (h0 : ∀ j ≤ k / 2, ∀ z ∈ U, iteratedDerivWithin j (fun t ↦ f t z) J 0 = 0)
    (hα : 0 < α) (hα' : α < 1) :
    Tendsto (fun ε ↦ chartParabolicSize K k α (chartShift ε f - f)) (𝓝[>] 0) (𝓝 0) := by
  unfold chartParabolicSize
  apply tendsto_sum_zero
  intro i _
  apply tendsto_sum_zero
  intro j _
  by_cases hij : i + 2*j ≤ k
  · simp only [ite_eq_left hij]
    obtain ⟨C,hC⟩ := mixed_lipschitz hf hU hK hu i j
    refine derivativeSize_delay hC hα hα' _ ?_
    intro ε hε p hp
    exact (hf.chartMixed_shift hU h0 hε i j (by omega) (prod_mono_right hu hp)).2
  simp only [ite_eq_right hij]
  exact tendsto_const_nhds

end Chart

section Manifold
local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]

/-- The same estimate on every compact subchart for a scalar family smooth
past the right endpoint. The prescribed initial derivatives are taken on
the original time interval. -/
theorem SmoothScalarFamily.chartParabolic_shift {H : X × ℝ → ℝ} {S : ℝ}
    (hH : SmoothScalarFamily (n := n) H S) (hS : 1 < S)
    (h0 : ∀ j ≤ k / 2, ∀ x : X, iteratedDerivWithin j (fun t ↦ H (x,t)) (Ico 0 S) 0 = 0)
    (hα : 0 < α) (hα' : α < 1) (e : Chart n X) {K : Set V(n)}
    (hK : IsCompact K) (hu : K ⊆ e.val.target) :
    let f := fun t z ↦ H (e.val.symm z,t)
    chartParabolicSize K k α f < ⊤ ∧
      (∀ ε, 0 ≤ ε → chartParabolicSize K k α (chartShift ε f) < ⊤) ∧
      Tendsto (fun ε ↦ chartParabolicSize K k α (chartShift ε f - f)) (𝓝[>] 0) (𝓝 0) := by
  let f := fun t z ↦ H (e.val.symm z,t)
  have hsub : J ⊆ Ico 0 S := fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hS⟩
  have hf : LocallySmoothOnProduct J e.val.target f := by
    intro t z ht hz
    obtain ⟨G,hG,he⟩ := hH e t z (hsub ht) hz
    exact ⟨G,hG,he.filter_mono (nhdsWithin_mono _ (prod_mono_left hsub))⟩
  have hs : J =ᶠ[𝓝 0] Ico 0 S := by
    filter_upwards [gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact ⟨fun ha ↦ hsub ha,fun ha ↦ ⟨ha.1,le_of_lt ht⟩⟩
  have hj : ∀ j ≤ k / 2, ∀ z ∈ e.val.target,
      iteratedDerivWithin j (fun t ↦ f t z) J 0 = 0 := by
    intro j hj z _
    refine Eq.trans ?_ (h0 j hj (e.val.symm z))
    simp only [f,iteratedDerivWithin_eq_iteratedFDerivWithin,iteratedFDerivWithin_congr_set hs]
  obtain ⟨ha,hb⟩ := hf.chartParabolicSize_finite e.val.open_target hK hu hj hα hα'
  exact ⟨ha,hb,hf.chartParabolicSize_shift_tendsto e.val.open_target hK hu hj hα hα'⟩

variable [CompactSpace X]

/-- A single finite family of compact coordinate sets covers the manifold
by its interiors, independently of the order and the family being measured. -/
theorem exists_compact_chart_cover (n : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace V(n) X] [CompactSpace X] :
    ∃ (s : Finset X) (e : X → Chart n X) (K : X → Set V(n)),
      (∀ x, IsCompact (K x) ∧ K x ⊆ (e x).val.target) ∧
      ∀ y, ∃ x ∈ s, y ∈ (e x).val.source ∧ (e x).val y ∈ interior (K x) := by
  let e : X → Chart n X := fun x ↦ ⟨chartAt V(n) x, chart_mem_atlas _ x⟩
  have hex (x : X) : ∃ K : Set V(n), (IsCompact K ∧ K ⊆ (e x).val.target) ∧
      (e x).val x ∈ interior K := by
    obtain ⟨K,hK,hx,hu⟩ := exists_compact_subset (e x).val.open_target
      ((e x).val.map_source (mem_chart_source _ _))
    exact ⟨K,⟨hK,hu⟩,hx⟩
  choose K hK hx using hex
  let U := fun x ↦ (e x).val.source ∩ (e x).val ⁻¹' interior (K x)
  have ho (x : X) : IsOpen (U x) := (e x).val.isOpen_inter_preimage isOpen_interior
  have hc : univ ⊆ ⋃ x, U x :=
    fun y _ ↦ mem_iUnion.mpr ⟨y,mem_chart_source _ _,hx y⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  refine ⟨s,e,K,hK,?_⟩
  intro y
  obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
  exact ⟨x,hx,hy⟩

variable [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] {w₀ χ : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- Apply the estimates to the actual log-determinant residual of a positive
trial potential. A fixed finite chart cover works for all k and α. The sum
uses chart derivatives. Comparison with covariant derivatives and parallel
transport for g₀ is a separate geometric issue. -/
theorem exists_trial_potential_with_chart_shift (hb : ∀ t ∈ J, IsKahler (w₀ + t • χ))
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) :
    ∃ (s : Finset X) (e : X → Chart n X) (K : X → Set V(n)),
      (∀ x, IsCompact (K x) ∧ K x ⊆ (e x).val.target) ∧
      (∀ y, ∃ x ∈ s, y ∈ (e x).val.source ∧ (e x).val y ∈ interior (K x)) ∧
      ∃ S : ℝ, 1 < S ∧ ∀ k : ℕ, ∃ ψ : ℝ → FunR,
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) S ∧
        ψ 0 = 0 ∧ (∀ t ∈ Ico 0 S, IsKahler (w₀ + t • χ + ddC n X (ψ t))) ∧
        let H : X × ℝ → ℝ := fun p ↦ derivWithin (fun r ↦ ψ r p.1) (Ico 0 S) p.2 -
          kahlerLog (w₀ + p.2 • χ + ddC n X (ψ p.2)) Ω p.1
        SmoothScalarFamily (n := n) H S ∧
        (∀ j ≤ k / 2, ∀ y : X, iteratedDerivWithin j (fun t ↦ H (y,t)) (Ico 0 S) 0 = 0) ∧
        ∀ α : ℝ, 0 < α → α < 1 →
          let f := fun x t z ↦ H ((e x).val.symm z,t)
          (∑ x ∈ s, chartParabolicSize (K x) (k-2) α (f x)) < ⊤ ∧
          (∀ ε, 0 ≤ ε → (∑ x ∈ s,
            chartParabolicSize (K x) (k-2) α (chartShift ε (f x))) < ⊤) ∧
          Tendsto (fun ε ↦ ∑ x ∈ s, chartParabolicSize (K x) (k-2) α (chartShift ε (f x) - f x))
            (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨s,e,K,hK,hcover⟩ := exists_compact_chart_cover n X
  obtain ⟨S,hS,hψ⟩ := exists_trial_potential_past_endpoint zero_lt_one hb Ω hχ
  refine ⟨s,e,K,hK,hcover,S,hS,?_⟩
  intro k
  obtain ⟨ψ,hψ,h0,hpos,_,hH,hj⟩ := hψ k
  refine ⟨ψ,hψ,h0,hpos,hH,hj,?_⟩
  intro α hα hα'
  have h (x : X) := hH.chartParabolic_shift (k := k-2) hS (fun j hm ↦ hj j (by omega))
    hα hα' (e x) (hK x).1 (hK x).2
  exact ⟨ENNReal.sum_lt_top.mpr (fun x _ ↦ (h x).1),
    fun ε hε ↦ ENNReal.sum_lt_top.mpr (fun x _ ↦ (h x).2.1 ε hε),
    tendsto_sum_zero s (fun x _ ↦ (h x).2.2)⟩

end Manifold
end KAWA
