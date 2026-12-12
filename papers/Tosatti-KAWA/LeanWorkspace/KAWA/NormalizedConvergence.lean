module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pointwise convergence in the proof of KAWA Theorem 5.3

The argument on pp. 41–42 uses the two scalar inequalities (5.5) and (5.6)
and ordinary differentiation in time. No compactness or elliptic estimates
are needed for pointwise convergence or for the sequence of vanishing speeds.
-/

public section
namespace KAWA
open Set Filter
open scoped Topology

private theorem corrected_antitone {φ d : ℝ → ℝ} {C a t₀ : ℝ} (h₀ : 0 ≤ t₀)
    (hd : ∀ T : ℝ, 0 < T → ∀ t ∈ Ico 0 T, HasDerivWithinAt φ (d t) (Ico 0 T) t)
    (hu : ∀ t : ℝ, t₀ ≤ t → d t ≤ C * (a+t) * Real.exp (-t)) :
    AntitoneOn (fun t ↦ φ t + C * (a+1+t) * Real.exp (-t)) (Ici t₀) := by
  intro s hs t ht hst
  let T := t+1
  have htT : t < T := lt_add_one t
  have hT := lt_of_le_of_lt (h₀.trans ht) htT
  have hD (u : ℝ) (hu' : u ∈ Ico t₀ T) :
      HasDerivWithinAt (fun t ↦ φ t + C * (a+1+t) * Real.exp (-t))
        (d u - C * (a+u) * Real.exp (-u)) (Ico t₀ T) u := by
    have hi := hasDerivAt_id' u
    have he : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-u)) u := by
      simpa using hi.neg.exp
    have hm := (((hi.const_add (a+1)).const_mul C).fun_mul he).hasDerivWithinAt
      (s := Ico t₀ T)
    have hf := (hd T hT u ⟨h₀.trans hu'.1, hu'.2⟩).mono (Ico_subset_Ico_left h₀)
    convert hf.fun_add hm using 1
    ring
  have hA := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico t₀ T)
    (f' := fun u ↦ d u - C * (a+u) * Real.exp (-u))
    (fun u hu' ↦ (hD u hu').continuousWithinAt)
    (fun u hu' ↦ (hD u (interior_subset hu')).mono interior_subset)
    (fun u hu' ↦ sub_nonpos.mpr (hu u (interior_subset hu').1))
  exact hA ⟨hs, hst.trans_lt htT⟩ ⟨ht, htT⟩ hst

/-- The exact correction on the tail in the display immediately after (5.9). -/
theorem normalized_potential_antitone {φ d : ℝ → ℝ} {C : ℝ}
    (hd : ∀ T : ℝ, 0 < T → ∀ t ∈ Ico 0 T, HasDerivWithinAt φ (d t) (Ico 0 T) t)
    (hu : ∀ t : ℝ, 1 ≤ t → d t ≤ C * t * Real.exp (-t)) :
    AntitoneOn (fun t ↦ φ t + C * (1+t) * Real.exp (-t)) (Ici 1) := by
  simpa using corrected_antitone (C := C) (a := 0) zero_le_one hd (by simpa using hu)

private theorem correction_tendsto_zero (C : ℝ) :
    Tendsto (fun t : ℝ ↦ C * (2+t) * Real.exp (-t)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2).add
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).const_mul C
  simpa only [pow_one, mul_zero, add_zero, add_mul, mul_add, mul_assoc] using h

/-- At a point with finite barrier value b, (5.5)–(5.6) imply convergence.
The correction used here is valid from t = 0 and gives the displayed upper
bound on the limit from any value of the potential. -/
theorem normalized_potential_tendsto {φ d : ℝ → ℝ} {b C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ T : ℝ, 0 < T → ∀ t ∈ Ico 0 T, HasDerivWithinAt φ (d t) (Ico 0 T) t)
    (hu : ∀ t : ℝ, 0 ≤ t → d t ≤ C * (1+t) * Real.exp (-t))
    (hl : ∀ t : ℝ, 0 ≤ t → b-C ≤ φ t + d t) :
    ∃ L : ℝ, Tendsto φ atTop (𝓝 L) ∧ b-C ≤ L ∧
      ∀ t : ℝ, 0 ≤ t → L ≤ φ t + C * (2+t) * Real.exp (-t) := by
  let F (t : ℝ) := φ t + C * (2+t) * Real.exp (-t)
  have hF : AntitoneOn F (Ici 0) := by
    simpa only [one_add_one_eq_two] using corrected_antitone le_rfl hd hu
  have hbound (t : ℝ) (ht : 0 ≤ t) : b - C ≤ F t := by
    have he := mul_nonneg hC (Real.exp_pos (-t)).le
    unfold F
    linarith only [he, hl t ht, hu t ht]
  let G (t : ℝ) := F (max t 0)
  have hG : Antitone G :=
    fun _ _ h ↦ hF (le_max_right _ _) (le_max_right _ _) (max_le_max h le_rfl)
  have hlo (t : ℝ) : b - C ≤ G t := hbound _ (le_max_right t 0)
  have hB : BddBelow (range G) := ⟨b-C, forall_mem_range.mpr hlo⟩
  refine ⟨⨅ t, G t, ?_, le_ciInf hlo, fun t ht ↦ ?_⟩
  · have h := (tendsto_atTop_ciInf hG hB).sub (correction_tendsto_zero C)
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [G, F, max_eq_left ht]
  · simpa only [G, F, max_eq_left ht] using ciInf_le hB t

/-- Pointwise convergence on any space of finite barrier values. Spatial
continuity of each time slice gives upper semicontinuity of the limit, even
when the barrier itself is discontinuous. -/
theorem normalized_potential_limit {X : Type*} [TopologicalSpace X]
    {φ d : ℝ → X → ℝ} {b : X → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hc : ∀ t : ℝ, 0 ≤ t → Continuous (φ t))
    (hd : ∀ T : ℝ, 0 < T → ∀ t ∈ Ico 0 T, ∀ x : X,
      HasDerivWithinAt (fun s ↦ φ s x) (d t x) (Ico 0 T) t)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ x : X, d t x ≤ C * (1+t) * Real.exp (-t))
    (hl : ∀ t : ℝ, 0 ≤ t → ∀ x : X, b x-C ≤ φ t x + d t x) :
    ∃ L : X → ℝ, UpperSemicontinuous L ∧ ∀ x : X,
      Tendsto (fun t ↦ φ t x) atTop (𝓝 (L x)) ∧ b x-C ≤ L x ∧
      ∀ t : ℝ, 0 ≤ t → L x ≤ φ t x + C * (2+t) * Real.exp (-t) := by
  have h (x : X) := normalized_potential_tendsto (φ := fun t ↦ φ t x) (d := fun t ↦ d t x)
    (b := b x) hC (fun T hT t ht ↦ hd T hT t ht x)
    (fun t ht ↦ hu t ht x) (fun t ht ↦ hl t ht x)
  choose L hL using h
  refine ⟨L, ?_, hL⟩
  intro x r hr
  have hlim := (hL x).1.add (correction_tendsto_zero C)
  rw [add_zero] at hlim
  obtain ⟨t,ht,hr'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hlim.eventually (gt_mem_nhds hr))).exists
  have hf : Continuous (fun y ↦ φ t y + C * (2+t) * Real.exp (-t)) :=
    (hc t ht).add continuous_const
  filter_upwards [hf.continuousAt.eventually (gt_mem_nhds hr')] with y hy
  exact lt_of_le_of_lt ((hL y).2.2 t ht) hy

/-- KAWA p. 42. At every fixed point where the potential has a finite
limit, the speed approaches zero along a sequence of times. No continuity
or convergence assumption on the speed is needed. -/
theorem normalized_speed_zero_sequence {φ d : ℝ → ℝ} {L : ℝ}
    (hd : ∀ T : ℝ, 0 < T → ∀ t ∈ Ico 0 T, HasDerivWithinAt φ (d t) (Ico 0 T) t)
    (hl : Tendsto φ atTop (𝓝 L)) :
    ∃ seq : ℕ → ℝ, (∀ k : ℕ, seq k ∈ Ioo (k : ℝ) ((k : ℝ)+1)) ∧
      Tendsto seq atTop atTop ∧ Tendsto (fun k ↦ d (seq k)) atTop (𝓝 0) := by
  have h (k : ℕ) : ∃ t ∈ Ioo (k : ℝ) ((k : ℝ)+1), d t = φ (k+1) - φ k := by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    let T := (k : ℝ) + 1 + 1
    have hT : (k : ℝ) + 1 < T := lt_add_one _
    have hD := hd T (hk.trans_lt ((lt_add_one _).trans hT))
    have hs : Icc (k : ℝ) (k+1) ⊆ Ico 0 T :=
      fun t ht ↦ ⟨hk.trans ht.1, ht.2.trans_lt hT⟩
    have hc : ContinuousOn φ (Icc (k : ℝ) (k+1)) :=
      fun t ht ↦ (hD t (hs ht)).continuousWithinAt.mono hs
    have ha : ∀ t ∈ Ioo (k : ℝ) (k+1), HasDerivAt φ (d t) t := by
      intro t ht
      exact (hD t (hs (Ioo_subset_Icc_self ht))).hasDerivAt
        (Ico_mem_nhds (hk.trans_lt ht.1) (ht.2.trans hT))
    simpa using exists_hasDerivAt_eq_slope φ d (lt_add_one (k : ℝ)) hc ha
  choose seq hs he using h
  have hk : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hk' : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ (lt_add_one _).le) hk
  refine ⟨seq, hs, tendsto_atTop_mono (fun k ↦ (hs k).1.le) hk, ?_⟩
  have h0 := (hl.comp hk').sub (hl.comp hk)
  rw [sub_self] at h0
  exact h0.congr fun k ↦ (he k).symm

end KAWA
