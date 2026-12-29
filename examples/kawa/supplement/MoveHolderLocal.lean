module

public import MoveHolderChart
import ShiftHessian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Compactly supported spatial translations on a real coordinate space

The cutoff is fixed before choosing the small translation vector. Both the
nonlinear map and its differential are inverted on the entire coordinate
space. The formula for the inverse differential uses real derivatives.
-/

public section
namespace KAWA
open Filter Set Function
open scoped Topology ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem inverse_rank_one {χ : E → ℝ} {z : E} (hχ : DifferentiableAt ℝ χ z) (a : E)
    (ha : ‖fderiv ℝ χ z‖ * ‖a‖ ≤ 1 / 2) :
    1 / 2 ≤ 1 + fderiv ℝ χ z a ∧ ∃ B : E ≃L[ℝ] E,
      HasFDerivAt (LocalShift.shift χ a) (B : E →L[ℝ] E) z ∧
      (∀ v, B.symm v = v - (fderiv ℝ χ z v / (1 + fderiv ℝ χ z a)) • a) ∧
      ‖(B.symm : E →L[ℝ] E)‖ ≤ 2 := by
  let l := fderiv ℝ χ z
  have hh := (l.le_opNorm a).trans ha
  rw [Real.norm_eq_abs,abs_le] at hh
  have hp : 1 / 2 ≤ 1 + l a := by linarith only [hh.1]
  have hn : 1 + l a ≠ 0 := by linarith only [hp]
  let L := fderiv ℝ (LocalShift.shift χ a) z
  let M := LocalShift.rankOne χ a z
  have he : LeftInverse M L := fun v ↦ (LocalShift.rankOne_inverse hχ hn v).2
  have he' : RightInverse M L := fun v ↦ (LocalShift.rankOne_inverse hχ hn v).1
  refine ⟨hp,ContinuousLinearEquiv.equivOfInverse L M he he',?_,?_,?_⟩
  · have hd : DifferentiableAt ℝ (LocalShift.shift χ a) z :=
      differentiableAt_id.add (hχ.smul_const a)
    exact hd.hasFDerivAt
  · intro v
    rw [div_eq_mul_inv,mul_comm]
    exact LocalShift.rankOne_apply χ a z v
  change ‖M‖ ≤ 2
  refine M.opNorm_le_bound (by norm_num) fun v ↦ ?_
  have h := l.le_opNorm (M v)
  have heq : M v + l (M v) • a = v :=
    (LocalShift.fderiv_shift_apply hχ a (M v)).symm.trans (he' v)
  have hv := norm_sub_le v (l (M v) • a)
  rw [← eq_sub_of_add_eq heq, norm_smul] at hv
  have ht := mul_le_mul_of_nonneg_right h (norm_nonneg a)
  have hu := mul_le_mul_of_nonneg_right ha (norm_nonneg (M v))
  nlinarith only [hv,ht,hu]

variable [FiniteDimensional ℝ E]

/-- The rank-one perturbation of the identity is a global diffeomorphism,
preserves every set containing the support and has a uniformly bounded
inverse differential for all sufficiently small parameters. -/
theorem eventually_local_translation {χ : E → ℝ} (hc : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (hb : ∀ z, χ z ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ a in 𝓝 (0 : E), ∃ g : E ≃ₜ E, (∀ z, g z = z + χ z • a) ∧
      ContDiff ℝ ∞ (g : E → E) ∧ ContDiff ℝ ∞ (g.symm : E → E) ∧
      LipschitzWith 2 g ∧ (∀ z, dist (g z) z ≤ ‖a‖) ∧
      (∀ U : Set E, tsupport χ ⊆ U → BijOn g U U) ∧
      ∀ z, let l := fderiv ℝ χ z
           1 / 2 ≤ 1 + l a ∧ ∃ B : E ≃L[ℝ] E,
             HasFDerivAt (g : E → E) (B : E →L[ℝ] E) z ∧
             (∀ v, B.symm v = v - (l v / (1 + l a)) • a) ∧
             ‖(B.symm : E →L[ℝ] E)‖ ≤ 2 := by
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hk hc (by simp)
  have ht : ∀ᶠ a in 𝓝 (0 : E), (C : ℝ) * ‖a‖ < 1 / 2 :=
    (continuous_const.mul continuous_norm).continuousAt.eventually
      (gt_mem_nhds (show (C : ℝ) * ‖(0 : E)‖ < 1 / 2 by simp))
  filter_upwards [ht] with a ha
  let f := fun z ↦ z + χ z • a
  let I := ContinuousLinearEquiv.refl ℝ E
  have hdiff (x y : E) : ‖χ x • a - χ y • a‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    rw [← sub_smul,norm_smul]
    have h := hC.dist_le_mul x y
    rw [dist_eq_norm,dist_eq_norm] at h
    calc
      _ ≤ (C * ‖x - y‖) * ‖a‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = (C * ‖a‖) * ‖x - y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha.le (norm_nonneg _)
  have hlin : ApproximatesLinearOn f (I : E →L[ℝ] E) univ (1/2) := by
    intro x _ y _
    change ‖x + χ x • a - (y + χ y • a) - (x-y)‖ ≤ ((1/2 : ℝ≥0) : ℝ) * _
    rw [add_sub_add_comm,add_sub_cancel_left]
    simpa using hdiff x y
  have hlt : Subsingleton E ∨ (1/2 : ℝ≥0) < ‖(I.symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    right
    change (1/2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
    rw [ContinuousLinearMap.nnNorm_id,inv_one]
    norm_num
  let g := hlin.toHomeomorph f hlt
  have hg : ContDiff ℝ ∞ (g : E → E) :=
    contDiff_id.add (hc.smul contDiff_const)
  have hd (z : E) :
      1 / 2 ≤ 1 + fderiv ℝ χ z a ∧ ∃ B : E ≃L[ℝ] E,
        HasFDerivAt (g : E → E) (B : E →L[ℝ] E) z ∧
        (∀ v, B.symm v = v - (fderiv ℝ χ z v / (1 + fderiv ℝ χ z a)) • a) ∧
        ‖(B.symm : E →L[ℝ] E)‖ ≤ 2 := by
    exact inverse_rank_one (hc.differentiable (by simp) z) a
      ((mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hC)
        (norm_nonneg a)).trans ha.le)
  choose B hB using fun z ↦ (hd z).2
  refine ⟨g,fun _ ↦ rfl,hg,g.contDiff_symm (fun z ↦ (hB z).1) hg,?_,?_,?_,hd⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm,dist_eq_norm]
    change ‖x + χ x • a - (y + χ y • a)‖ ≤ ((2 : ℝ≥0) : ℝ) * ‖x-y‖
    rw [add_sub_add_comm,NNReal.coe_ofNat]
    exact (norm_add_le _ _).trans (by linarith only [hdiff x y,norm_nonneg (x-y)])
  · intro z
    change dist (z + χ z • a) z ≤ ‖a‖
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (hb z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb z).2
  · intro U hU
    have ho (z : E) (hz : z ∉ U) : g z = z := by
      have h : χ z = 0 := notMem_support.mp (fun h ↦ hz (hU (subset_tsupport χ h)))
      change z + χ z • a = z
      rw [h,zero_smul,add_zero]
    refine ⟨fun z hz ↦ ?_,g.injective.injOn,fun z hz ↦ ?_⟩
    · by_contra hn
      exact hn ((g.injective (ho _ hn)).symm ▸ hz)
    · obtain ⟨w,rfl⟩ := g.surjective z
      exact ⟨w,by_contra fun hn ↦ hn ((ho w hn) ▸ hz),rfl⟩

/-- A single cutoff serves all small vectors, and the shift is an exact
translation on a fixed neighborhood of the chosen center. -/
theorem exists_shift_cutoff {K : Set E} {x : E} (hx : x ∈ interior K) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧ tsupport χ ⊆ interior K ∧
      ∀ᶠ z in 𝓝 x, χ z = 1 := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx)
  obtain ⟨χ,hχ,hb,hu,he⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) (Metric.isOpen_ball (x := x) (ε := r)) Metric.isClosed_closedBall
    (Metric.closedBall_subset_ball (half_lt_self hr))
  have hh : support χ ⊆ Metric.closedBall x r := hu ▸ Metric.ball_subset_closedBall
  refine ⟨χ,hχ,HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hh,
    fun z ↦ hb (mem_range_self z),(closure_minimal hh Metric.isClosed_closedBall).trans hs,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds x (half_pos hr)] with z hz
  exact (he z).mp hz

variable {n : ℕ} {X : Type*} {s : Finset X} {K : X → Set (Fin n → ℂ)} {α β : ℝ}
local notation "J" => Icc (0 : ℝ) 1
local notation "V" => (Fin n → ℂ)

/-- Move just one piece in the disjoint chart graph. Unmoved pieces keep
their exact original values. The conclusion uses the same cutoff as the
diffeomorphism lemma. No overlap agreement is claimed for chart pieces. -/
theorem exists_chartPieces_shift (u : ↥(chartPieces s K α)) (hβ : 0 < β) (ha : β < α)
    (i : ↥s) {χ : V → ℝ} (hc : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (hb : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hs : tsupport χ ⊆ K i) :
    ∃ b : V → ↥(chartPieces s K β), ContinuousAt b 0 ∧
      ∀ᶠ a in 𝓝 (0 : V), (∀ p : J ×ˢ K i, ∃ h : p.val.2 + χ p.val.2 • a ∈ K i,
        (b a).val.1 ⟨i,p⟩ =
          u.val.1 ⟨i,⟨(p.val.1,p.val.2 + χ p.val.2 • a),p.property.1,h⟩⟩) ∧
        ∀ j : ↥s, j ≠ i → ∀ p : J ×ˢ K j, (b a).val.1 ⟨j,p⟩ = u.val.1 ⟨j,p⟩ := by
  classical
  let φ := fun (a : V) (j : X) (z : V) ↦ if j = i.val then z + χ z • a else z
  have h0 : ∀ j ∈ s, ∀ z ∈ K j, φ 0 j z = z := by simp [φ]
  have hm : ∀ᶠ a in 𝓝 (0 : V), ∀ j ∈ s, MapsTo (φ a j) (K j) (K j) ∧
      LipschitzOnWith 2 (φ a j) (K j) ∧ ∀ z ∈ K j, dist (φ a j z) z ≤ ‖a‖ := by
    filter_upwards [eventually_local_translation hc hk hb] with a h
    obtain ⟨g,hg,_,_,hL,hd,hU,_⟩ := h
    intro j _
    by_cases he : j = i.val
    · subst j
      have heq : φ a i = g := by ext1 z; simp [φ,hg]
      rw [heq]
      exact ⟨(hU _ hs).mapsTo,hL.lipschitzOnWith,fun z _ ↦ hd z⟩
    · have heq : φ a j = id := by ext1 z; simp [φ,he]
      rw [heq]
      exact ⟨mapsTo_id _,(LipschitzWith.id.weaken (by norm_num)).lipschitzOnWith,
        fun z _ ↦ by simp⟩
  have hr : Tendsto (fun a : V ↦ ‖a‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using (continuous_norm.tendsto (0 : V))
  obtain ⟨b,hb,hb'⟩ := exists_chartPieces_move u hβ ha 2 hr h0 hm
  refine ⟨b,hb,?_⟩
  filter_upwards [hb'] with a h
  constructor
  · intro p
    simpa only [φ,ite_true] using h ⟨i,p⟩
  · intro j hj p
    have hv : j.val ≠ i.val := fun e ↦ hj (Subtype.ext e)
    obtain ⟨h₁,h₂⟩ := h ⟨j,p⟩
    simpa only [φ,ite_eq_right hv] using h₂

end KAWA
