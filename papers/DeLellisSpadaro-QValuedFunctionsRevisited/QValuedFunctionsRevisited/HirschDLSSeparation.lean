module

public import QValuedFunctionsRevisited.HirschClustering
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # De Lellis–Spadaro's separation lemma

Proves Lemma 3.8 of arXiv:0803.0060v4 with the specified
coefficient (ε/3)^(3^Q) and the convention of infinite separation
when the support has only one point.
-/

public section
noncomputable section
namespace BoundaryMinimizers
open scoped ENNReal

private theorem cubic_bound (n : ℕ) : (n+4)^3+1 ≤ 3^(n+4) := by
  induction n with
  | zero => decide
  | succ n ih =>
    calc
      _ ≤ ((n+4)^3+1)*3 := by ring_nf; omega
      _ ≤ 3^(n+4)*3 := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ 3 (n+4)).symm

private theorem choose_exponent (Q : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ 4 ≤ 3^m ∧ 2*(Q+1) ≤ 3^m ∧ m*(Q*Q)+1 ≤ 3^Q := by
  rcases Q with _ | _ | _ | _ | n
  · exact ⟨2, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨2, by decide⟩
  · change ∃ m : ℕ, 1 ≤ m ∧ 4 ≤ 3^m ∧ 2*(n+4+1) ≤ 3^m ∧ m*((n+4)*(n+4))+1 ≤ 3^(n+4)
    have hc := cubic_bound n
    refine ⟨n+4,by omega,?_,?_,?_⟩
    · exact (show 4 ≤ (n+4)^3+1 by ring_nf; omega).trans hc
    · exact (show 2*(n+4+1) ≤ (n+4)^3+1 by ring_nf; omega).trans hc
    · simpa [pow_succ, mul_assoc] using hc

/-- The numerical separation constant constructed by the clustering proof
dominates the exact coefficient in DLS, Lemma 3.8. -/
theorem dls_separation_constant_le (Q : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    (ε/3)^(3^Q) ≤ hirschClusterConstant Q ε := by
  obtain ⟨m,hm,h₄,hQ,hexp⟩ := choose_exponent Q
  let b := ε/3
  let c := min (1/4 : ℝ) (ε/(2*((Q:ℝ)+1)))
  have hb : 0 < b := by dsimp [b]; positivity
  have hb' : b ≤ 1/2 := by dsimp [b]; linarith
  have he : ε^m ≤ ε := by
    simpa using pow_le_pow_of_le_one hε.le hε'.le hm
  have h₄' : (4:ℝ) ≤ 3^m := by exact_mod_cast h₄
  have hQ' : 2*((Q:ℝ)+1) ≤ (3:ℝ)^m := by exact_mod_cast hQ
  have hc : b^m ≤ c := by
    have hp : b^m ≤ ε/(3:ℝ)^m := by
      rw [show b^m = ε^m/(3:ℝ)^m from div_pow ε 3 m]
      apply div_le_div_of_nonneg_right he (by positivity)
    apply le_min
    · apply hp.trans
      calc ε/(3:ℝ)^m ≤ 1/(3:ℝ)^m := div_le_div_of_nonneg_right hε'.le (by positivity)
           _ ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) h₄'
    · exact hp.trans (div_le_div_of_nonneg_left hε.le (by positivity) hQ')
  change b^(3^Q) ≤ c^(Q*Q)/2
  calc
    _ ≤ b^(m*(Q*Q)+1) := pow_le_pow_of_le_one hb.le (by linarith) hexp
    _ = (b^m)^(Q*Q)*b := by rw [pow_succ,pow_mul]
    _ ≤ c^(Q*Q)*(1/2) := mul_le_mul (pow_le_pow_left₀ (by positivity) hc _) hb' hb.le
      (pow_nonneg ((pow_nonneg hb.le m).trans hc) _)
    _ = _ := by ring

/-- Separation in the extended nonnegative reals using the DLS convention. -/
def dlsSeparation {E : Type*} [MetricSpace E] {Q : ℕ} (T : Sym E Q) : ℝ≥0∞ := by
  classical
  exact if ∃ a ∈ T, ∃ b ∈ T, a ≠ b then ENNReal.ofReal (hirschSeparation T) else ⊤

/-- De Lellis–Spadaro, Lemma 3.8, equations (3.12)–(3.13), in the extended reals.
The witness keeps the precise paper coefficient and has finite separation. -/
theorem dls_lemma_3_8 {E : Type*} [NormedAddCommGroup E] {Q : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) (T : Sym E Q) (hfinite : dlsSeparation T < ⊤) :
    ∃ S : Sym E Q,
      ENNReal.ofReal (((ε/3)^(3^Q))*Metric.diam {x | x ∈ T}) ≤ dlsSeparation S ∧
      dlsSeparation S < ⊤ ∧ ENNReal.ofReal (matchingDist S T) ≤
        ENNReal.ofReal ε * dlsSeparation S := by
  classical
  have hp : ∃ a ∈ T, ∃ b ∈ T, a ≠ b := by
    by_contra h
    simp [dlsSeparation,h] at hfinite
  obtain ⟨a,ha,b,hb,hab⟩ := hp
  have hbd : Bornology.IsBounded {x | x ∈ T} := by
    have hf := T.val.toFinset.finite_toSet
    exact hf.isBounded.subset (fun x hx => Multiset.mem_toFinset.mpr hx)
  have hd : 0 < Metric.diam {x | x ∈ T} :=
    (dist_pos.mpr hab).trans_le (Metric.dist_le_diam_of_mem hbd ha hb)
  obtain ⟨S,_,hne,hs⟩ := hirsch_b4_explicit Q hε E T hd
  have hcoef := dls_separation_constant_le Q hε hε'
  have hstrict := (mul_le_mul_of_nonneg_right hcoef hd.le).trans_lt hs
  have hsp : ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
    exact (hirschSeparation_pos_iff S).mp ((by positivity : 0 < ((ε/3)^(3^Q))*Metric.diam {x | x ∈ T}).trans hstrict)
  have hds : dlsSeparation S = ENNReal.ofReal (hirschSeparation S) := by simp [dlsSeparation,hsp]
  refine ⟨S,hds ▸ ENNReal.ofReal_le_ofReal hstrict.le, hds ▸ ENNReal.ofReal_lt_top, ?_⟩
  rw [hds, ← ENNReal.ofReal_mul hε.le, matchingDist_comm]
  exact ENNReal.ofReal_le_ofReal hne.le

end BoundaryMinimizers
