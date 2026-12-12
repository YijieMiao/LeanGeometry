module

public import LeanWorkspace.KAWA.ConeTime

/-! # The normalization of the finite-time class in KAWA §4

Write `w` for the initial class, `c` for the first Chern class and `r` for the
Ricci class. TeX line 193 gives `r = (2π) • c`. Lines 864, 923 and 1110 agree
with this convention. In lines 884, 902, 928 and 1002, using `2πT` as the
coefficient of the Ricci form takes the ray strictly past its boundary.

These results concern the cone calculation. They do not construct a compact
Kähler manifold or a flow, and do not address the convergence in Theorem 4.3.
-/

public section

namespace KAWA
open Real Set
open scoped ENNReal

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {w v c r : E}

/-- Interpolation between the initial class and a candidate endpoint. -/
theorem interpolate_endpoint (w v : E) {T : ℝ} (hT : 0 < T) (t : ℝ) :
    T⁻¹ • ((T - t) • w + t • (w - T • v)) = w - t • v := by
  rw [smul_sub, ← add_sub_assoc, ← add_smul, sub_add_cancel, smul_sub,
    inv_smul_smul₀ hT.ne', smul_comm t T, inv_smul_smul₀ hT.ne']

private theorem one_lt_two_pi : (1 : ℝ) < 2 * π :=
  (one_lt_two.trans_le two_le_pi).trans (lt_mul_of_one_lt_left pi_pos one_lt_two)

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  {C : ConvexCone ℝ E}

/-- Once a ray from an interior point reaches the frontier of an open convex cone,
every strictly later point is outside the closure. -/
theorem ray_notMem_closure_after_coneTime (hC : IsOpen (C : Set E)) (hw : w ∈ C)
    (hfin : coneTime C w v ≠ ∞) {s : ℝ} (hs : (coneTime C w v).toReal < s) :
    w + s • v ∉ closure (C : Set E) := by
  intro hm
  have hf := ray_mem_frontier_of_coneTime_ne_top hC hw hfin
  rw [hC.frontier_eq] at hf
  exact hf.2 (ray_mem_before_closure hC hw ENNReal.toReal_nonneg hs hm)

/-- Joint check of the two endpoint expressions. The coefficient of the Ricci
class is the time itself. The coefficient of the first Chern class is 2π times
that time. The two classes obtained by multiplying the Ricci class by these
two different factors cannot agree, for any finite ray time. -/
theorem ricci_normalization (hC : IsOpen (C : Set E)) (hw : w ∈ C)
    (hr : r = (2 * π) • c) (hfin : coneTime C w (-r) ≠ ∞) :
    let T := (coneTime C w (-r)).toReal
    0 < T ∧
    w - T • r = w - (2 * π * T) • c ∧
    w - T • r ∈ frontier (C : Set E) ∧
    w - (2 * π * T) • r ∉ closure (C : Set E) ∧
    w - (2 * π * T) • r ≠ w - (2 * π * T) • c := by
  intro T
  have ht : 0 < T := ENNReal.toReal_pos (coneTime_pos hC hw (-r)).ne' hfin
  have he : w - T • r = w - (2 * π * T) • c := by
    rw [hr, smul_smul, mul_comm T]
  have hf : w - T • r ∈ frontier (C : Set E) := by
    simpa only [smul_neg, sub_eq_add_neg] using ray_mem_frontier_of_coneTime_ne_top hC hw hfin
  have hn : w - (2 * π * T) • r ∉ closure (C : Set E) := by
    simpa only [smul_neg, sub_eq_add_neg] using
      ray_notMem_closure_after_coneTime hC hw hfin (lt_mul_of_one_lt_left ht one_lt_two_pi)
  refine ⟨ht, he, hf, hn, ?_⟩
  rw [← he]
  exact fun h ↦ hn (h.symm ▸ frontier_subset_closure hf)

/-- At every positive time the interpolated class of TeX lines 928–930 differs
from the evolving class if one uses the printed endpoint. Using the endpoint of
line 1110 gives the evolving class for every time. -/
theorem ricci_interpolation (hC : IsOpen (C : Set E)) (hw : w ∈ C)
    (hfin : coneTime C w (-r) ≠ ∞) :
    let T := (coneTime C w (-r)).toReal
    (∀ t : ℝ, T⁻¹ • ((T - t) • w + t • (w - T • r)) = w - t • r) ∧
    ∀ t : ℝ, 0 < t →
      T⁻¹ • ((T - t) • w + t • (w - (2 * π * T) • r)) ≠ w - t • r := by
  intro T
  have ht : 0 < T := ENNReal.toReal_pos (coneTime_pos hC hw (-r)).ne' hfin
  have hr : r ≠ 0 := by
    intro he
    have hf := ray_mem_frontier_of_coneTime_ne_top hC hw hfin
    rw [hC.frontier_eq, he, neg_zero, smul_zero, add_zero] at hf
    exact hf.2 hw
  refine ⟨interpolate_endpoint w r ht, fun t hpos ↦ ?_⟩
  rw [mul_comm (2 * π) T, mul_smul, interpolate_endpoint w _ ht, smul_smul, mul_comm t]
  exact fun h ↦ (lt_mul_of_one_lt_left hpos one_lt_two_pi).ne'
    (smul_left_injective ℝ hr (sub_right_inj.mp h))

/-- A concrete witness on the positive real half-line. Here the Chern coefficient
is 1, the initial and Ricci classes are 2π, and the cone time is exactly 1. -/
theorem ricci_normalization_real_example :
    let C := ConvexCone.strictlyPositive ℝ ℝ
    let w : ℝ := 2 * π
    let r : ℝ := (2 * π) • (1 : ℝ)
    IsOpen (C : Set ℝ) ∧ w ∈ C ∧ coneTime C w (-r) = 1 ∧
    w - (1 : ℝ) • r ∈ frontier (C : Set ℝ) ∧
    w - (2 * π * 1) • r ∉ closure (C : Set ℝ) := by
  intro C w r
  have ho : IsOpen (C : Set ℝ) := isOpen_Ioi
  have hw : w ∈ C := mul_pos zero_lt_two pi_pos
  have hf : w + (1 : ℝ) • (-r) ∈ frontier (C : Set ℝ) := by
    rw [ConvexCone.coe_strictlyPositive, frontier_Ioi, mem_singleton_iff, one_smul]
    simp only [w, r, smul_eq_mul, mul_one, add_neg_cancel]
  have ht := coneTime_eq_of_ray_mem_frontier ho hw zero_lt_one hf
  rw [ENNReal.ofReal_one] at ht
  have hfin : coneTime C w (-r) ≠ ∞ := ht.trans_ne ENNReal.one_ne_top
  have h := ricci_normalization ho hw (c := (1 : ℝ)) (r := r) rfl hfin
  dsimp only at h
  rw [ht, ENNReal.toReal_one] at h
  exact ⟨ho, hw, ht, h.2.2.1, h.2.2.2.1⟩

end KAWA
