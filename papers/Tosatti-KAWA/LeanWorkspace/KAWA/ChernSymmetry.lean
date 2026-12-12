module

public import LeanWorkspace.KAWA.RicciContraction
import Mathlib.Tactic.Linarith

/-!
# Torsion freeness of the Chern connection in KAWA §2.2

The real exterior derivative supplies the required three-term identity.
Type (1,1) supplies invariance under rotating both arguments by i.
-/

public section
namespace KAWA

open Matrix Complex Filter ContinuousAlternatingMap
open scoped Matrix.Norms.Elementwise Topology ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

private theorem alt_two_swap (A : V [⋀^Fin 2]→L[ℝ] ℝ) (u v : V) :
    A ![u,v] = -A ![v,u] := by
  have h := A.toAlternatingMap.map_swap ![v,u] (show (0 : Fin 2) ≠ 1 by decide)
  rw [show (![v,u] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![u,v] by
    funext i
    fin_cases i <;> simp] at h
  exact h

private theorem closed_three (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (u p v : V) :
    fderiv ℝ (w.val e) z u ![p,v] - fderiv ℝ (w.val e) z p ![u,v] -
      fderiv ℝ (w.val e) z v ![p,u] = 0 := by
  have h := DFunLike.congr_fun (w.property.2.1 e z hz).2.1 ![u,p,v]
  rw [extDeriv, alternatizeUncurryFin_apply, Fin.sum_univ_three] at h
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have h0 : (0 : Fin 3).removeNth ![u,p,v] = ![p,v] := by
    funext i
    fin_cases i <;> rfl
  have h1 : (1 : Fin 3).removeNth ![u,p,v] = ![u,v] := by
    funext i
    fin_cases i <;> rfl
  have h2 : (2 : Fin 3).removeNth ![u,p,v] = ![u,p] := by
    funext i
    fin_cases i <;> rfl
  rw [h0, h1, h2, show (2 : Fin 3).val = 2 by rfl, neg_one_sq, one_smul] at h
  change _ + _ + fderiv ℝ (w.val e) z v ![u,p] = (0 : ℝ) at h
  rw [alt_two_swap _ u p] at h
  simpa only [sub_eq_add_neg] using h

private theorem rotated (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (p u v : V) :
    fderiv ℝ (w.val e) z p ![I • u,I • v] = fderiv ℝ (w.val e) z p ![u,v] := by
  have h (u v : V) :
      fderiv ℝ (fun y ↦ w.val e y ![u,v]) z p = fderiv ℝ (w.val e) z p ![u,v] := by
    have hh := (ContinuousAlternatingMap.apply ℝ V ℝ ![u,v]).hasFDerivAt.comp z
      ((w.property.2.1 e z hz).1.differentiableAt (by simp)).hasFDerivAt
    exact congrArg (· p) hh.fderiv
  rw [← h, ← h]
  have heq : (fun y ↦ w.val e y ![I • u,I • v]) =ᶠ[𝓝 z] (fun y ↦ w.val e y ![u,v]) := by
    filter_upwards [e.val.open_target.mem_nhds hz] with y hy
    rw [metricMatrix_eval w e hy, metricMatrix_eval w e hy, star_smul, mulVec_smul,
      smul_dotProduct, dotProduct_smul, star_def, conj_I, smul_smul, neg_mul, I_mul_I,
      neg_neg, one_smul]
  rw [heq.fderiv_eq]

private theorem metricMatrix_direction (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (u : V) (l j : Fin n) :
    fderiv ℝ (metricMatrix w e) z u l j =
      ((fderiv ℝ (w.val e) z u ![Pi.single l 1,I • Pi.single j 1] / 2 : ℝ) : ℂ) +
        ((fderiv ℝ (w.val e) z u ![Pi.single l 1,Pi.single j 1] / 2 : ℝ) : ℂ) * I := by
  let L (v : V) := Complex.ofRealCLM.comp
    ((2 : ℝ)⁻¹ • ContinuousAlternatingMap.apply ℝ V ℝ ![Pi.single l 1,v])
  let T := L (I • Pi.single j 1) + I • L (Pi.single j 1)
  have hT (A : V [⋀^Fin 2]→L[ℝ] ℝ) : T A =
      ((A ![Pi.single l 1,I • Pi.single j 1] / 2 : ℝ) : ℂ) +
        ((A ![Pi.single l 1,Pi.single j 1] / 2 : ℝ) : ℂ) * I := by
    change (((2 : ℝ)⁻¹ * A ![Pi.single l 1,I • Pi.single j 1] : ℝ) : ℂ) +
      I * (((2 : ℝ)⁻¹ * A ![Pi.single l 1,Pi.single j 1] : ℝ) : ℂ) = _
    simp only [div_eq_inv_mul, mul_comm I]
  have hd := (w.property.2.1 e z hz).1.differentiableAt (by simp)
  have heq : (fun y ↦ metricMatrix w e y l j) = T ∘ w.val e :=
    funext fun y ↦ (hT (w.val e y)).symm
  rw [← fderiv_matrix_entry_apply ((metricMatrix_smooth w e hz).differentiableAt (by simp)),
    heq, (T.hasFDerivAt.comp z hd.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hT]

/-- Invariance under simultaneous rotation makes the rotated pairing symmetric. -/
private theorem half_rotated (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (p u v : V) :
    fderiv ℝ (w.val e) z p ![u,I • v] = fderiv ℝ (w.val e) z p ![v,I • u] := by
  have h := rotated w e hz p u (I • v)
  rw [smul_smul, I_mul_I, neg_one_smul, alt_two_swap] at h
  rw [← h]
  have ha (A : V [⋀^Fin 2]→L[ℝ] ℝ) : A ![-v,I • u] = -A ![v,I • u] := by
    have h := A.toAlternatingMap.map_update_neg ![v,I • u] (0 : Fin 2) v
    rw [show Function.update ![v,I • u] (0 : Fin 2) (-v) = ![-v,I • u] by
      funext i
      fin_cases i <;> simp,
      show Function.update ![v,I • u] (0 : Fin 2) v = ![v,I • u] by
        funext i
        fin_cases i <;> simp] at h
    exact h
  rw [ha, neg_neg]

/-- The (1,0) derivative of a closed real (1,1) form is symmetric in
its two holomorphic indices. No positivity is needed for this identity. -/
theorem metricMatrix_wirtinger_symm (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (i j l : Fin n) :
    wirtinger (metricMatrix w e) z (Pi.single i 1) l j =
      wirtinger (metricMatrix w e) z (Pi.single j 1) l i := by
  simp only [wirtinger, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  erw [metricMatrix_direction w e hz, metricMatrix_direction w e hz,
    metricMatrix_direction w e hz, metricMatrix_direction w e hz]
  apply Complex.ext <;>
    simp only [← div_eq_inv_mul, div_ofNat_re, div_ofNat_im, add_re, add_im, sub_re, sub_im,
      I_mul_re, I_mul_im, mul_I_re, mul_I_im, ofReal_re, ofReal_im]
  · linarith only [closed_three w e hz (Pi.single i 1) (Pi.single l 1) (I • Pi.single j 1),
      closed_three w e hz (Pi.single j 1) (Pi.single l 1) (I • Pi.single i 1),
      half_rotated w e hz (Pi.single l 1) (Pi.single i 1) (Pi.single j 1)]
  · linarith only [closed_three w e hz (Pi.single i 1) (Pi.single l 1) (Pi.single j 1),
      closed_three w e hz (I • Pi.single i 1) (Pi.single l 1) (I • Pi.single j 1),
      rotated w e hz (Pi.single l 1) (Pi.single i 1) (Pi.single j 1)]

variable [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {w : ↥(closedForms n X)}

/-- Symmetry of the two lower holomorphic indices of the Chern connection
of a Kähler metric, from the closedness of its two-form. -/
theorem chernSymbol_symm (_hw : IsKahler w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (i j k : Fin n) :
    chernSymbol w e z i k j = chernSymbol w e z j k i := by
  simp only [chernSymbol, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ ↦ congrArg (_ * ·)
    (metricMatrix_wirtinger_symm w e hz i j l)

/-- The symmetry persists after the antiholomorphic derivative defining curvature. -/
theorem chernCurvature_symm (hw : IsKahler w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (i j k l : Fin n) :
    chernCurvature w e z k l j i = chernCurvature w e z i l j k := by
  have he : (fun y ↦ chernSymbol w e y k j i) =ᶠ[𝓝 z] (fun y ↦ chernSymbol w e y i j k) :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ chernSymbol_symm hw e hy k i j
  rw [chernCurvature_coordinates hw e hz, chernCurvature_coordinates hw e hz]
  unfold wirtingerBar
  rw [he.fderiv_eq (𝕜 := ℝ)]

/-- Symmetry in the first and third indices of the lowered curvature tensor. -/
theorem loweredCurvature_symm (hw : IsKahler w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (i j k l : Fin n) :
    loweredCurvature w e z k l j i = loweredCurvature w e z i l j k := by
  rw [loweredCurvature_coordinates, loweredCurvature_coordinates]
  exact Finset.sum_congr rfl fun p _ ↦ congrArg (_ * ·)
    (chernCurvature_symm hw e hz i p k l)

end KAWA
