module

public import CTNormalExtension
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Normal and tangential coordinate blocks in arbitrary dimension -/

public section
noncomputable section
namespace KAWA.CT
open Matrix Set Filter
open scoped ContDiff Topology MatrixOrder ComplexOrder

variable (p k : ℕ)
local notation "V" => (Fin (p + k) → ℂ)
local notation "W" => (Fin k → ℂ)
local notation "M" => Matrix (Fin (p + k)) (Fin (p + k)) ℂ

/-- The last `k` coordinates in the order of (3.2). -/
@[expose] def tangentCoords : V →L[ℂ] W :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.natAdd p i)

/-- Inclusion by setting the first `p` coordinates to zero. -/
@[expose] def tangentIncl : W →L[ℂ] V :=
  LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := W) (F' := V) {
    toFun := fun y ↦ Fin.append (0 : Fin p → ℂ) y
    map_add' := by
      intro x y
      funext i
      induction i using Fin.addCases <;>
        simp only [Pi.add_apply, Fin.append_left, Pi.zero_apply, add_zero, Fin.append_right]
    map_smul' := by
      intro c x
      funext i
      induction i using Fin.addCases <;>
        simp only [Pi.smul_apply, Fin.append_left, Pi.zero_apply, smul_zero, Fin.append_right,
          RingHom.id_apply]
  }

/-- The first `p` coordinates with the Euclidean norm. -/
@[expose] def normalCoords : V →L[ℂ] EuclideanSpace ℂ (Fin p) :=
  (EuclideanSpace.equiv (Fin p) ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.castAdd k i))

variable {p k}

theorem tangentCoords_apply (x : V) (i : Fin k) :
    tangentCoords p k x i = x (Fin.natAdd p i) := rfl

theorem tangentIncl_apply (y : W) :
    tangentIncl p k y = Fin.append (0 : Fin p → ℂ) y := rfl

theorem normalCoords_apply (x : V) (i : Fin p) :
    normalCoords p k x i = x (Fin.castAdd k i) := rfl

theorem normalCoords_sq (x : V) :
    ‖normalCoords p k x‖ ^ 2 = ∑ i : Fin p, ‖x (Fin.castAdd k i)‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq (normalCoords p k x)

theorem normalCoords_eq_zero (x : V) :
    normalCoords p k x = 0 ↔ ∀ i : Fin p, x (Fin.castAdd k i) = 0 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ PiLp.ext h⟩
  rw [← normalCoords_apply x i, h]
  rfl

theorem tangentCoords_tangentIncl (p : ℕ) (y : W) :
    tangentCoords p k (tangentIncl p k y) = y := by
  funext i
  exact Fin.append_right (0 : Fin p → ℂ) y i

theorem normalCoords_tangentIncl (p : ℕ) (y : W) :
    normalCoords p k (tangentIncl p k y) = 0 :=
  (normalCoords_eq_zero (tangentIncl p k y)).mpr fun i ↦ Fin.append_left (0 : Fin p → ℂ) y i

theorem tangentIncl_tangentCoords (x : V) (hx : normalCoords p k x = 0) :
    tangentIncl p k (tangentCoords p k x) = x := by
  rw [tangentIncl_apply, ← show (fun i ↦ x (Fin.castAdd k i)) = 0 from
    funext ((normalCoords_eq_zero _).mp hx)]
  exact Fin.append_castAdd_natAdd

/-- The matrix of the restriction to the submanifold is the lower right block. -/
theorem lineValue_tangentIncl (H : M) (w : W) :
    lineValue H (tangentIncl p k w) =
      lineValue (H.submatrix (Fin.natAdd p) (Fin.natAdd p)) w := by
  simp only [lineValue, tangentIncl_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add,
    Pi.star_apply, Fin.append_left, Pi.zero_apply, star_zero, zero_mul, mul_zero,
    Finset.sum_const_zero, zero_add, Fin.append_right, Matrix.submatrix_apply]

theorem lineValue_le_of_le {ι : Type*} [Fintype ι] {H G : Matrix ι ι ℂ}
    (h : H ≤ G) (v : ι → ℂ) : lineValue H v ≤ lineValue G v := by
  have hq : 0 ≤ (star v ⬝ᵥ (G - H) *ᵥ v).re := (Matrix.le_iff.mp h).re_dotProduct_nonneg v
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at hq
  exact sub_nonneg.mp hq

/-- The printed sum of squares uses the Euclidean normal norm even though
the ambient coordinate chart has the product norm. -/
theorem normalExtension_coords (f : W → ℝ) (g : V → ℝ) (A : ℝ) :
    normalExtension (tangentCoords p k) (normalCoords p k) f g A =
      fun x ↦ f (fun i ↦ x (Fin.natAdd p i)) +
        A * (∑ i : Fin p, ‖x (Fin.castAdd k i)‖ ^ 2) + g x := by
  funext x
  rw [normalExtension, normalCoords_sq]
  rfl

end KAWA.CT
