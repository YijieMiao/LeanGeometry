module

public import LeanWorkspace.KAWA.KahlerVolume
public import LeanWorkspace.KAWA.MetricTrace

/-!
# The coefficient of a product of (1,1) forms in a holomorphic chart

We use the interleaved reference volume ∏ⱼ (i dzⱼ ∧ dżⱼ).
The permutations of the holomorphic and antiholomorphic positions contribute
independent signs. Matrices in the expansion have holomorphic rows as printed
in §2, so chart matrices from the sesquilinear convention are transposed.
-/

public section
namespace KAWA
open Matrix Equiv
open scoped Manifold ContDiff ComplexOrder

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- Signed coordinate expansion for n possibly different factors. -/
@[expose] noncomputable def topWedgeCoeff (B : Fin n → Mat) : ℂ :=
  ∑ τ : Perm (Fin n), ∑ σ : Perm (Fin n),
    (Perm.sign τ : ℤ) * ((Perm.sign σ : ℤ) * ∏ i, B i (σ i) (τ i))

private theorem signed_column_sum (τ : Perm (Fin n)) (G : Mat) :
    (∑ σ : Perm (Fin n), (Perm.sign τ : ℤ) *
      ((Perm.sign σ : ℤ) * ∏ i, G (σ i) (τ i))) = G.det := by
  rw [← Finset.mul_sum]
  change ((Perm.sign τ : ℤ) : ℂ) * (∑ σ : Perm (Fin n),
    (Perm.sign σ : ℤ) * ∏ i, G.submatrix id τ (σ i) i) = _
  rw [← Matrix.det_apply', Matrix.det_permute', ← mul_assoc, ← Int.cast_mul,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]

/-- The coefficient of ωⁿ, including the degree-zero convention. -/
theorem topWedgeCoeff_self (G : Mat) :
    topWedgeCoeff (fun _ ↦ G) = (n.factorial : ℂ) * G.det := by
  simp only [topWedgeCoeff, signed_column_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private theorem topWedgeCoeff_one_slot (k : Fin n) (A G : Mat) :
    topWedgeCoeff (fun i ↦ if i = k then A else G) =
      ∑ τ : Perm (Fin n), (G.updateCol (τ k) (A.col (τ k))).det := by
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← signed_column_sum τ]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases h : i = k
  · subst i
    simp [Matrix.col]
  simp only [Matrix.updateCol_apply, τ.injective.eq_iff, ite_eq_right h]

private theorem perm_average (k : Fin n) (c : Fin n → ℂ) :
    (n : ℂ) * (∑ τ : Perm (Fin n), c (τ k)) =
      (n.factorial : ℂ) * ∑ j, c j := by
  have h (j : Fin n) : (∑ τ : Perm (Fin n), c (τ j)) = ∑ τ : Perm (Fin n), c (τ k) := by
    simpa only [Equiv.coe_mulRight, Perm.mul_apply, Equiv.swap_apply_left] using
      Equiv.sum_comp (Equiv.mulRight (Equiv.swap k j)) (fun τ ↦ c (τ k))
  calc
    _ = ∑ j : Fin n, ∑ τ : Perm (Fin n), c (τ j) := by
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Equiv.sum_comp, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]

/-- The column expansion also works for singular matrices, before division. -/
theorem topWedgeCoeff_mixed_adjugate (k : Fin n) (A G : Mat) :
    (n : ℂ) * topWedgeCoeff (fun i ↦ if i = k then A else G) =
      (n.factorial : ℂ) * (G.adjugate * A).trace := by
  rw [topWedgeCoeff_one_slot, perm_average k (fun j ↦ (G.updateCol j (A.col j)).det)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl

/-- One arbitrary factor A in any slot, with invertible G elsewhere. -/
theorem topWedgeCoeff_mixed (k : Fin n) (A G : Mat) (hG : G.det ≠ 0) :
    (n : ℂ) * topWedgeCoeff (fun i ↦ if i = k then A else G) =
      (G⁻¹ * A).trace * topWedgeCoeff (fun _ ↦ G) := by
  have ha : G.adjugate = G.det • G⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hG, one_smul]
  rw [topWedgeCoeff_mixed_adjugate, ha, Matrix.smul_mul, trace_smul, smul_eq_mul,
    topWedgeCoeff_self, ← mul_assoc, mul_comm]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {w : ↥(closedForms n X)}

/-- In every chart, the positive density is the signed expansion of ωⁿ. -/
theorem kahlerVolume_density_eq_topWedgeCoeff (hw : IsKahler w) (e : Chart n X)
    {z : Fin n → ℂ} (hz : z ∈ e.val.target) :
    ((kahlerVolume w hw).density e z : ℂ) =
      topWedgeCoeff (fun _ ↦ (metricMatrix w e z)ᵀ) := by
  rw [kahlerVolume_apply hw e hz, Complex.ofReal_mul, Complex.ofReal_natCast,
    metricMatrix_det_real hw e hz, topWedgeCoeff_self, Matrix.det_transpose]

/-- §2.3, n α ∧ ωⁿ⁻¹ = (tr_ω α) ωⁿ in each holomorphic chart.
No closedness condition is imposed on α. -/
theorem wedgeTrace (hn : 0 < n) (hw : IsKahler w) {a : RawForm n X} (ha : IsReal11 a)
    (e : Chart n X) {z : Fin n → ℂ} (hz : z ∈ e.val.target) :
    (n : ℂ) * topWedgeCoeff (fun i ↦
      if i = ⟨0, hn⟩ then (formMatrix a e z)ᵀ else (metricMatrix w e z)ᵀ) =
      (realFormTrace hw ha (e.val.symm z) : ℂ) *
        topWedgeCoeff (fun _ ↦ (metricMatrix w e z)ᵀ) := by
  have hG : (metricMatrix w e z)ᵀ.det ≠ 0 := by
    rw [det_transpose]
    exact (metricMatrix_posDef hw e hz).det_pos.ne'
  rw [topWedgeCoeff_mixed _ _ _ hG, realFormTrace_apply hw ha e hz,
    ← Matrix.transpose_nonsing_inv, ← Matrix.transpose_mul, Matrix.trace_transpose,
    Matrix.trace_mul_comm]

end KAWA
