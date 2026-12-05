module

public import QValuedFunctionsRevisited.HirschSeparation
import QValuedFunctionsRevisited.MatchingTopology
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separation of configurations with positive diameter

A corrected form of Hirsch, Appendix B, Lemma B.4. The zero-diameter case is
excluded and both strict inequalities in the source are retained. A gap among
Q² + 1 disjoint distance ranges gives clusters with a uniform relative diameter.
-/

public section
noncomputable section
namespace BoundaryMinimizers

open Set Metric

private theorem exists_scale_gap {ι : Type*} [Fintype ι] (f : ι → ℝ) {D c : ℝ}
    (hD : 0 < D) (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ k ≤ Fintype.card ι, ∀ i, f i < D*c^k → f i ≤ c*(D*c^k) := by
  classical
  let N := Fintype.card ι
  by_contra! hn
  have hw (k : Fin (N+1)) : ∃ i, f i < D*c^(k:ℕ) ∧ c*(D*c^(k:ℕ)) < f i :=
    hn k.val (Nat.le_of_lt_succ k.isLt)
  choose w hu hl using hw
  have hne {k l : Fin (N+1)} (hkl : k < l) : w k ≠ w l := by
    intro he
    have hpow : c^(l:ℕ) ≤ c^((k:ℕ)+1) := pow_le_pow_of_le_one hc.le hc1 hkl
    have hscale := mul_le_mul_of_nonneg_left hpow hD.le
    rw [pow_succ] at hscale
    have hleft := hl k
    rw [he] at hleft
    linarith [hu l]
  have hinj : Function.Injective w := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (hne h he)
    · exact h
    · exact False.elim (hne h he.symm)
  have hcard := Fintype.card_le_of_injective w hinj
  simp [N] at hcard

private theorem exists_clusters {E : Type*} [MetricSpace E] [Nonempty E] (A : Set E)
    {c r : ℝ} (hr : 0 < r) (hc : c ≤ 1/4)
    (hgap : ∀ x ∈ A, ∀ y ∈ A, dist x y < r → dist x y ≤ c*r) :
    ∃ P : E → E, (∀ x ∈ A, P x ∈ A ∧ dist x (P x) ≤ c*r) ∧
      ∀ x ∈ A, ∀ y ∈ A, P x ≠ P y → r ≤ dist (P x) (P y) := by
  classical
  let U (x : E) := {y | y ∈ A ∧ dist x y < r}
  let pick (s : Set E) : E := if h : s.Nonempty then h.choose else Classical.arbitrary E
  let P := fun x => pick (U x)
  have near (x) (hx : x ∈ A) : P x ∈ A ∧ dist x (P x) < r := by
    have hs : (U x).Nonempty := ⟨x, hx, by simpa using hr⟩
    have hp : pick (U x) ∈ U x := by simp only [pick, dite_eq_left hs]; exact hs.choose_spec
    exact hp
  have within (x) (hx : x ∈ A) := hgap x hx _ (near x hx).1 (near x hx).2
  have same {x y} (hx : x ∈ A) (hy : y ∈ A) (hxy : dist x y < r) : P x = P y := by
    apply congrArg pick
    ext z
    have step {a b} (ha : a ∈ A) (hb : b ∈ A) (hab : dist a b < r) :
        z ∈ U b → z ∈ U a := by
      rintro ⟨hz, hbz⟩
      refine ⟨hz, ?_⟩
      linarith [dist_triangle a b z, hgap _ ha _ hb hab, hgap _ hb _ hz hbz,
        mul_le_mul_of_nonneg_right hc hr.le]
    exact ⟨step hy hx (dist_comm x y ▸ hxy),step hx hy hxy⟩
  refine ⟨P, fun x hx => ⟨(near x hx).1,within x hx⟩, ?_⟩
  intro x hx y hy hne
  by_contra! hlt
  apply hne (same hx hy ?_)
  have H := hgap _ (near x hx).1 _ (near y hy).1 hlt
  have Hy := within y hy
  rw [dist_comm y (P y)] at Hy
  linarith [within x hx, dist_triangle x (P x) y, dist_triangle (P x) (P y) y,
    mul_le_mul_of_nonneg_right hc hr.le]

private theorem sheets_range {E : Type*} {Q : ℕ} (T : Sym E Q) (x : E) :
    x ∈ T ↔ ∃ i, sheets T i = x := by
  change x ∈ T.val ↔ _
  rw [← ofFn_sheets T]
  simp [List.mem_ofFn]

private theorem matchingDist_map_le {E : Type*} [NormedAddCommGroup E] {Q : ℕ}
    (T : Sym E Q) (P : E → E) (d : ℝ) (hd : 0 ≤ d)
    (hP : ∀ x ∈ T, dist x (P x) ≤ d) :
    matchingDist T (T.map P) ≤ (Q+1 : ℝ)*d := by
  have hlabel : (List.ofFn (fun i => P (sheets T i)) : Multiset E) = (T.map P).val := by
    rw [List.ofFn_comp', ← Multiset.map_coe, ofFn_sheets]
    exact (Sym.coe_map T P).symm
  apply (matchingDist_le_pairingCost _ _ (ofFn_sheets T) hlabel).trans
  rw [pairingCost_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _ : Fin Q, d^2 := Finset.sum_le_sum (fun i _ => by
      apply pow_le_pow_left₀ dist_nonneg
      exact hP _ ((sheets_range T _).mpr ⟨i,rfl⟩))
    _ = Q*d^2 := by simp
    _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ (Q:ℝ)^2 + Q + 1 by positivity) (sq_nonneg d)]

/-- A uniform coefficient in the separation estimate for positive-diameter tuples. -/
@[expose] def hirschClusterConstant (Q : ℕ) (ε : ℝ) : ℝ :=
  (min (1/4 : ℝ) (ε / (2*((Q:ℝ)+1))))^(Q*Q)/2

theorem hirsch_b4_explicit (Q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ (E : Type*) [NormedAddCommGroup E] (T : Sym E Q),
      0 < Metric.diam {x | x ∈ T} →
      ∃ S : Sym E Q, (∀ x ∈ S, x ∈ T) ∧ matchingDist T S < ε * hirschSeparation S ∧
        hirschClusterConstant Q ε * Metric.diam {x | x ∈ T} < hirschSeparation S := by
  classical
  let c := min (1/4 : ℝ) (ε / (2*((Q:ℝ)+1)))
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc4 : c ≤ 1/4 := min_le_left _ _
  have hc1 : c ≤ 1 := by linarith
  have hcε : ((Q:ℝ)+1)*c < ε := by
    have h := (le_div_iff₀ (show (0:ℝ)<2*((Q:ℝ)+1) by positivity)).mp
      (min_le_right (1/4 : ℝ) (ε / (2*((Q:ℝ)+1))))
    change c * (2*((Q:ℝ)+1)) ≤ ε at h
    linarith
  intro E inst T hD
  let A := {x | x ∈ T}
  let D := Metric.diam A
  obtain ⟨k,hk,hgap⟩ := exists_scale_gap
    (fun i : Fin Q × Fin Q => dist (sheets T i.1) (sheets T i.2)) hD hc hc1
  have hk' : k ≤ Q*Q := by simpa using hk
  let r := D*c^k
  have hr : 0 < r := mul_pos hD (pow_pos hc k)
  have hrD : r ≤ D := by
    simpa only [pow_zero, mul_one] using
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc.le hc1 (Nat.zero_le k)) hD.le
  have hscale : ∀ x ∈ A, ∀ y ∈ A, dist x y < r → dist x y ≤ c*r := by
    intro x hx y hy
    obtain ⟨i,rfl⟩ := (sheets_range T _).mp hx
    obtain ⟨j,rfl⟩ := (sheets_range T _).mp hy
    exact hgap (i,j)
  obtain ⟨P,hP,hsep⟩ := exists_clusters A hr hc4 hscale
  let S := T.map P
  have hmem {x} (hx : x ∈ T) : P x ∈ S := Sym.mem_map.mpr ⟨x,hx,rfl⟩
  have hne : ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by
    by_contra! hn
    have hdiam : D ≤ 2*(c*r) := by
      apply Metric.diam_le_of_forall_dist_le (by positivity)
      intro x hx y hy
      have he := hn _ (hmem hx) _ (hmem hy)
      have htail := (hP y hy).2
      rw [dist_comm y (P y), ← he] at htail
      linarith [dist_triangle x (P x) y, (hP x hx).2]
    linarith [mul_le_mul_of_nonneg_right hc4 hr.le]
  have hrs : r ≤ hirschSeparation S := by
    apply le_hirschSeparation hne
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := Sym.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := Sym.mem_map.mp hy
    exact hsep _ ha _ hb
  refine ⟨S, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Sym.mem_map.mp hx
    exact (hP z hz).1
  · calc
      _ ≤ ((Q:ℝ)+1)*(c*r) := matchingDist_map_le T P _ (mul_nonneg hc.le hr.le)
        (fun x hx => (hP x hx).2)
      _ = (((Q:ℝ)+1)*c)*r := (mul_assoc _ _ _).symm
      _ < ε*r := mul_lt_mul_of_pos_right hcε hr
      _ ≤ _ := mul_le_mul_of_nonneg_left hrs hε.le
  · apply lt_of_lt_of_le _ hrs
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc.le hc1 hk') hD.le
    change c^(Q*Q)/2 * D < D*c^k
    nlinarith [mul_pos hD (pow_pos hc (Q*Q))]

/-- Hirsch B.4 for every positive-diameter tuple, with a uniform constant chosen
before the target space. Both strict estimates hold for every ε > 0. -/
theorem hirsch_b4_positive_diameter (Q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ β > (0:ℝ), ∀ (E : Type*) [NormedAddCommGroup E] (T : Sym E Q),
      0 < Metric.diam {x | x ∈ T} →
      ∃ S : Sym E Q, (∀ x ∈ S, x ∈ T) ∧ matchingDist T S < ε * hirschSeparation S ∧
        β * Metric.diam {x | x ∈ T} < hirschSeparation S := by
  refine ⟨hirschClusterConstant Q ε, ?_, hirsch_b4_explicit Q hε⟩
  have h : 0 < min (1/4 : ℝ) (ε/(2*((Q:ℝ)+1))) := lt_min (by norm_num) (by positivity)
  unfold hirschClusterConstant
  positivity

/-- A version over all tuples. It retains the strict estimates at positive diameter
and takes S = T at zero diameter, where weak inequalities are the possible ones. -/
theorem hirsch_b4_all_tuples (Q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ β > (0:ℝ), ∀ (E : Type*) [NormedAddCommGroup E] (T : Sym E Q),
      ∃ S : Sym E Q, (∀ x ∈ S, x ∈ T) ∧ matchingDist T S ≤ ε * hirschSeparation S ∧
        β * Metric.diam {x | x ∈ T} ≤ hirschSeparation S ∧
        (Metric.diam {x | x ∈ T} = 0 → S = T) ∧
        (0 < Metric.diam {x | x ∈ T} →
          matchingDist T S < ε * hirschSeparation S ∧
          β * Metric.diam {x | x ∈ T} < hirschSeparation S) := by
  obtain ⟨β,hβ,H⟩ := hirsch_b4_positive_diameter Q hε
  refine ⟨β,hβ,?_⟩
  intro E inst T
  by_cases hd : 0 < Metric.diam {x | x ∈ T}
  · obtain ⟨S,hs,h₁,h₂⟩ := H E T hd
    exact ⟨S,hs,h₁.le,h₂.le,fun hz => (hd.ne' hz).elim,fun _ => ⟨h₁,h₂⟩⟩
  · have hz := le_antisymm (not_lt.mp hd) Metric.diam_nonneg
    refine ⟨T,fun _ h => h, ?_, ?_,fun _ => rfl, fun h => (hd h).elim⟩
    · rw [matchingDist_self]
      exact mul_nonneg hε.le (hirschSeparation_nonneg _)
    · rw [hz, mul_zero]
      exact hirschSeparation_nonneg _

end BoundaryMinimizers
