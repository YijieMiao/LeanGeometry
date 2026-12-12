module

public import LeanWorkspace.KAWA.Volume

/-!
# The positive (n,n) forms of §2.2 and their local densities

A top bidegree tensor is alternating in two blocks of n vectors. We evaluate
the second block on conjugated coordinates, so this block is conjugate linear
in the original vectors. The density transformation law follows from pullback
in these two blocks. No choice of a global frame enters the equivalence.
-/

public section
namespace KAWA
open Complex Module
open scoped ComplexOrder ContDiff

/-- The two alternating blocks, in coordinates on V and the conjugate space. -/
abbrev TopNN (n : ℕ) :=
  (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ((Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ)

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "E" => (Pi.basisFun ℂ (Fin n))

/-- Evaluation on ordinary vectors in the two blocks. -/
@[expose] noncomputable def topEval (A : TopNN n) (v w : Fin n → V) : ℂ :=
  A v (star w)

/-- Collecting the holomorphic factors to the left requires n choose 2 swaps. -/
@[expose] noncomputable def volumePhase (n : ℕ) : ℂ :=
  I ^ n * (-1 : ℂ) ^ n.choose 2

theorem volumePhase_ne_zero (n : ℕ) : volumePhase n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ I_ne_zero) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

/-- The standard interleaved frame i dz₁ ∧ dż₁ ∧ ⋯ ∧ i dzₙ ∧ dżₙ. -/
@[expose] noncomputable def volumeFrame (n : ℕ) : TopNN n :=
  volumePhase n • (Pi.basisFun ℂ (Fin n)).det.smulRight (Pi.basisFun ℂ (Fin n)).det

/-- A complex coefficient defined by evaluation, before imposing positivity. -/
@[expose] noncomputable def topCoeff (A : TopNN n) : ℂ :=
  A E E / volumePhase n

private theorem topNN_expand (A : TopNN n) :
    A = (E).det.smulRight (A E) := by
  refine (E).ext_alternating fun i hi ↦ ?_
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
  change A (E ∘ σ) = ((E).det.smulRight (A E)) (E ∘ σ)
  rw [AlternatingMap.map_perm, AlternatingMap.map_perm, AlternatingMap.smulRight_apply,
    Basis.det_self, one_smul]

/-- The frame spans all top bidegree tensors, with the stated normalization. -/
theorem topCoeff_smul_frame (A : TopNN n) : topCoeff A • volumeFrame n = A := by
  unfold topCoeff volumeFrame
  rw [smul_smul, div_mul_cancel₀ _ (volumePhase_ne_zero n)]
  conv_rhs => rw [topNN_expand A, AlternatingMap.eq_smul_basis_det E (A E)]
  refine AlternatingMap.ext fun v ↦ ?_
  rw [smul_apply, AlternatingMap.smulRight_apply,
    AlternatingMap.smulRight_apply, smul_comm]

theorem topCoeff_frame (r : ℂ) : topCoeff (r • volumeFrame n) = r := by
  simp only [topCoeff, volumeFrame, smul_apply, AlternatingMap.smulRight_apply,
    Basis.det_self, smul_eq_mul, mul_one, mul_div_cancel_right₀ _ (volumePhase_ne_zero n)]

private theorem det_conj_frame (w : Fin n → V) : (E).det (star w) = star ((E).det w) := by
  rw [Pi.basisFun_det]
  exact ((starRingEnd ℂ).map_det (Matrix.of w)).symm

theorem volumeFrame_eval (v w : Fin n → V) :
    topEval (volumeFrame n) v w = volumePhase n * (E).det v * star ((E).det w) := by
  simp only [topEval, volumeFrame, smul_apply, AlternatingMap.smulRight_apply,
    smul_eq_mul, det_conj_frame, mul_assoc]

theorem topEval_eq (A : TopNN n) (v w : Fin n → V) :
    topEval A v w = topCoeff A * (volumePhase n * (E).det v * star ((E).det w)) := by
  conv_lhs => rw [← topCoeff_smul_frame A]
  rw [← volumeFrame_eval]
  rfl

/-- Pullback by any complex linear map, even a singular one. -/
theorem topEval_pullback (A : TopNN n) (L : V →ₗ[ℂ] V) (v w : Fin n → V) :
    topEval A (L ∘ v) (L ∘ w) =
      (normSq (LinearMap.toMatrix' L).det : ℂ) * topEval A v w := by
  rw [topEval_eq, topEval_eq, Basis.det_comp, Basis.det_comp, LinearMap.det_toMatrix',
    normSq_eq_conj_mul_self, star_mul, Complex.star_def]
  ring

theorem topEval_change_iff (A B : TopNN n) (L : V →ₗ[ℂ] V) :
    (∀ v w : Fin n → V, topEval A v w = topEval B (L ∘ v) (L ∘ w)) ↔
      topCoeff A = (normSq (LinearMap.toMatrix' L).det : ℂ) * topCoeff B := by
  constructor
  · intro h
    have hh := h E E
    rw [topEval_pullback, topEval_eq, topEval_eq, Basis.det_self, star_one, mul_one, mul_one,
      ← mul_assoc] at hh
    exact mul_right_cancel₀ (volumePhase_ne_zero n) hh
  · intro h v w
    rw [topEval_pullback, topEval_eq, topEval_eq, h, mul_assoc]

/-- Positivity in each basis is equivalent to positivity of the one coefficient. -/
theorem topEval_positive_iff (A : TopNN n) :
    (∀ b : Basis (Fin n) ℂ V, 0 < topEval A b b / volumePhase n) ↔ 0 < topCoeff A := by
  have h (b : Basis (Fin n) ℂ V) :
      topEval A b b / volumePhase n = topCoeff A * (normSq ((E).det b) : ℂ) := by
    rw [topEval_eq, normSq_eq_conj_mul_self, Complex.star_def,
      div_eq_iff (volumePhase_ne_zero n)]
    ring
  constructor
  · intro hp
    simpa only [h, Basis.det_self, map_one, ofReal_one, mul_one] using hp E
  · intro hp b
    rw [h]
    exact mul_pos hp (pos_iff.mpr ⟨normSq_pos.mpr ((E).isUnit_det b).ne_zero, rfl⟩)

/-- A positive smooth (n,n) form with transition law expressed solely by
pullback. Positivity is required in every basis, and smoothness is tested
on each pair of constant tuples of vectors. -/
structure PositiveTopForm (n : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] where
  form : Chart n X → (Fin n → ℂ) → TopNN n
  off : ∀ e z, z ∉ e.val.target → form e z = 0
  positive : ∀ e z, z ∈ e.val.target → ∀ b : Basis (Fin n) ℂ (Fin n → ℂ),
    0 < topEval (form e z) b b / volumePhase n
  smooth : ∀ e z, z ∈ e.val.target → ∀ v w,
    ContDiffAt ℝ ∞ (fun y ↦ topEval (form e y) v w) z
  change : ∀ e f z, z ∈ e.val.target → e.val.symm z ∈ f.val.source →
    let L := fderiv ℂ (f.val ∘ e.val.symm) z
    ∀ v w, topEval (form e z) v w =
      topEval (form f (f.val (e.val.symm z))) (L ∘ v) (L ∘ w)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

/-- The chart coefficients of a positive form are real, including off target. -/
theorem PositiveTopForm.coeff_real (Θ : PositiveTopForm n X) (e : Chart n X) (z : V) :
    ((topCoeff (Θ.form e z)).re : ℂ) = topCoeff (Θ.form e z) := by
  by_cases hz : z ∈ e.val.target
  · exact Complex.ext (ofReal_re _)
      (pos_iff.mp ((topEval_positive_iff _).mp (Θ.positive e z hz))).2
  rw [Θ.off e z hz]
  simp [topCoeff]

private theorem topCoeff_as_eval (A : TopNN n) :
    topCoeff A = topEval A E E / volumePhase n := by
  rw [topEval_eq, Basis.det_self, star_one, mul_one, mul_one,
    mul_div_cancel_right₀ _ (volumePhase_ne_zero n)]

/-- Conversion uses the frame itself, including its phase. -/
@[expose] noncomputable def PositiveVolume.toTopForm (Ω : PositiveVolume n X) :
    PositiveTopForm n X where
  form e z := (Ω.density e z : ℂ) • volumeFrame n
  off e z hz := by rw [Ω.off e z hz, ofReal_zero, zero_smul]
  positive e z hz := by
    rw [topEval_positive_iff, topCoeff_frame]
    exact pos_iff.mpr ⟨Ω.positive e z hz, rfl⟩
  smooth e z hz v w := by
    simp only [topEval_eq, topCoeff_frame]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (Ω.smooth e z hz)).mul contDiffAt_const
  change e f z hz hx := by
    apply (topEval_change_iff _ _ (fderiv ℂ (f.val ∘ e.val.symm) z).toLinearMap).mpr
    rw [topCoeff_frame, topCoeff_frame, Ω.change e f z hz hx, Complex.ofReal_mul]
    rfl

/-- Recovering densities from the tensors. The overlap rule is deduced from
the pullback condition by evaluating on the standard frame. -/
@[expose] noncomputable def PositiveTopForm.toVolume (Θ : PositiveTopForm n X) :
    PositiveVolume n X where
  density e z := (topCoeff (Θ.form e z)).re
  off e z hz := by rw [Θ.off e z hz]; simp [topCoeff]
  positive e z hz := (pos_iff.mp ((topEval_positive_iff _).mp (Θ.positive e z hz))).1
  smooth e z hz := by
    simp only [topCoeff_as_eval]
    exact Complex.reCLM.contDiff.contDiffAt.comp z
      ((Θ.smooth e z hz E E).div_const (volumePhase n))
  change e f z hz hx := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Θ.coeff_real, Θ.coeff_real]
    exact (topEval_change_iff _ _ (fderiv ℂ (f.val ∘ e.val.symm) z).toLinearMap).mp
      (Θ.change e f z hz hx)

/-- Positive volume densities and positive alternating top forms are equivalent. -/
@[expose] noncomputable def positiveVolumeEquivTopForm :
    PositiveVolume n X ≃ PositiveTopForm n X where
  toFun := PositiveVolume.toTopForm
  invFun := PositiveTopForm.toVolume
  left_inv Ω := by
    apply volume_ext
    intro e z _
    exact congrArg Complex.re (topCoeff_frame (n := n) (Ω.density e z : ℂ))
  right_inv Θ := by
    have h : Θ.toVolume.toTopForm.form = Θ.form := by
      funext e z
      change ((topCoeff (Θ.form e z)).re : ℂ) • volumeFrame n = _
      rw [Θ.coeff_real, topCoeff_smul_frame]
    generalize Θ.toVolume.toTopForm = Φ at h ⊢
    cases Θ
    cases Φ
    congr

theorem positiveVolumeEquivTopForm_eval (Ω : PositiveVolume n X) (e : Chart n X) (z : V)
    (v w : Fin n → V) :
    topEval ((positiveVolumeEquivTopForm Ω).form e z) v w =
      (Ω.density e z : ℂ) * (volumePhase n * (E).det v * star ((E).det w)) := by
  rw [← volumeFrame_eval]
  rfl

theorem positiveVolumeEquivTopForm_symm_density (Θ : PositiveTopForm n X) (e : Chart n X)
    (z : V) :
    ((positiveVolumeEquivTopForm.symm Θ).density e z : ℂ) = Θ.form e z E E / volumePhase n :=
  Θ.coeff_real e z

end KAWA
