module
public import LeanWorkspace.KAWA.CurvatureScale
public import LeanWorkspace.KAWA.CurvatureContinuity
public import LeanWorkspace.KAWA.FlowMaximal
import Mathlib.Tactic.Linarith

/-! # The singularity types in KAWA §6.3 and the exponential change of time -/

public section
namespace KAWA
open Matrix Filter Set
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise Kronecker ComplexOrder ENNReal
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}

/-- Type I at the finite actual maximal time. -/
@[expose] def IsTypeI (a : ↥(closedForms n X)) (v : ℝ → ↥(closedForms n X)) (S : ℝ) : Prop :=
  IsKahlerRicciFlow a v S ∧ 0 < S ∧ ENNReal.ofReal S = flowTime a ∧
    (⨆ t ∈ Ico 0 S, ⨆ x : X, (((S - t) * riemannNorm (v t) x : ℝ) : EReal)) < ⊤

/-- Type IIa at the finite actual maximal time. -/
@[expose] def IsTypeIIa (a : ↥(closedForms n X)) (v : ℝ → ↥(closedForms n X)) (S : ℝ) : Prop :=
  IsKahlerRicciFlow a v S ∧ 0 < S ∧ ENNReal.ofReal S = flowTime a ∧
    (⨆ t ∈ Ico 0 S, ⨆ x : X, (((S - t) * riemannNorm (v t) x : ℝ) : EReal)) = ⊤

/-- Type III at infinity. -/
@[expose] def IsTypeIII (a : ↥(closedForms n X)) (v : ℝ → ↥(closedForms n X)) : Prop :=
  IsKahlerRicciFlowOn a v ⊤ ∧
    (⨆ t ∈ Ici (0 : ℝ), ⨆ x : X, ((t * riemannNorm (v t) x : ℝ) : EReal)) < ⊤

/-- Type IIb at infinity. -/
@[expose] def IsTypeIIb (a : ↥(closedForms n X)) (v : ℝ → ↥(closedForms n X)) : Prop :=
  IsKahlerRicciFlowOn a v ⊤ ∧
    (⨆ t ∈ Ici (0 : ℝ), ⨆ x : X, ((t * riemannNorm (v t) x : ℝ) : EReal)) = ⊤

private theorem positive_all (hw : IsKahlerRicciFlowOn w₀ w ⊤) {s : ℝ} (hs : 0 ≤ s) :
    IsKahler (w s) :=
  (hw (s+1) (by linarith) le_top).2.2.choose s ⟨hs, lt_add_one s⟩

private theorem bound_initial (hw : IsKahlerRicciFlowOn w₀ w ⊤) :
    ∃ B : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : X, riemannNorm (w s) x ≤ B := by
  have hc := continuousOn_riemannNorm (hw 2 (by norm_num) le_top)
  have hsub : Icc (0 : ℝ) 1 ⊆ Ico 0 2 := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt (by norm_num)⟩
  obtain ⟨B,hB⟩ := (isCompact_univ.prod isCompact_Icc).bddAbove_image
    (hc.mono (prod_mono_right hsub))
  exact ⟨B, fun s hs x ↦ hB ⟨(x,s), ⟨mem_univ _, hs⟩, rfl⟩⟩

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem weight_nonneg (a : ↥(closedForms n X)) (x : X) : 0 ≤ riemannNorm a x :=
  Real.sqrt_nonneg _

theorem isTypeIII_iff_normalized_bound (hw : IsKahlerRicciFlowOn w₀ w ⊤) :
    IsTypeIII w₀ w ↔ ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : X,
      riemannNorm (Real.exp (-t) • w (Real.exp t - 1)) x ≤ C := by
  constructor
  · intro h
    let S := ⨆ t ∈ Ici (0 : ℝ), ⨆ x : X, ((t * riemannNorm (w t) x : ℝ) : EReal)
    have hS (s : ℝ) (hs : 0 ≤ s) (x : X) : s * riemannNorm (w s) x ≤ S.toReal := by
      apply EReal.coe_le_coe_iff.mp
      exact le_trans (le_iSup_of_le s (le_iSup_of_le (show s ∈ Ici (0 : ℝ) from hs)
        (le_iSup (fun y : X ↦ ((s * riemannNorm (w s) y : ℝ) : EReal)) x))) (EReal.le_coe_toReal h.2.ne)
    obtain ⟨B,hB⟩ := bound_initial hw
    refine ⟨max 1 (max (B + S.toReal) (2 * S.toReal)), zero_lt_one.trans_le (le_max_left _ _),
      fun t ht x ↦ ?_⟩
    let s := Real.exp t - 1
    have hs : 0 ≤ s := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)
    rw [riemannNorm_smul (positive_all hw hs) (Real.exp_pos _), Real.exp_neg, inv_inv]
    change Real.exp t * riemannNorm (w s) x ≤ _
    rw [show Real.exp t = s + 1 by exact (sub_add_cancel _ _).symm, add_mul, one_mul]
    apply le_trans _ (le_max_right _ _)
    rcases le_total s 1 with hsmall | hlarge
    · exact le_trans (by linarith only [hS s hs x, hB s ⟨hs,hsmall⟩ x]) (le_max_left _ _)
    · have hmul := mul_le_mul_of_nonneg_right hlarge (weight_nonneg (w s) x)
      exact le_trans (by linarith only [hS s hs x, hmul]) (le_max_right _ _)
  · rintro ⟨C,_,hC⟩
    refine ⟨hw, lt_of_le_of_lt ?_ (EReal.coe_lt_top C)⟩
    refine iSup_le fun s ↦ iSup_le fun hs ↦ iSup_le fun x ↦ EReal.coe_le_coe ?_
    have hs' : 0 ≤ s := hs
    have h := hC (Real.log (s+1)) (Real.log_nonneg (by linarith)) x
    rw [Real.exp_log (by linarith : 0 < s+1), add_sub_cancel_right,
      riemannNorm_smul (positive_all hw hs') (Real.exp_pos _), Real.exp_neg, inv_inv,
      Real.exp_log (by linarith : 0 < s+1)] at h
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (weight_nonneg _ _)).trans h

theorem isTypeIIb_iff_not_normalized_bound (hw : IsKahlerRicciFlowOn w₀ w ⊤) :
    IsTypeIIb w₀ w ↔ ¬ ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : X,
      riemannNorm (Real.exp (-t) • w (Real.exp t - 1)) x ≤ C := by
  rw [← isTypeIII_iff_normalized_bound hw, IsTypeIIb, IsTypeIII]
  simp only [hw, true_and, not_lt, top_le_iff]

end KAWA
