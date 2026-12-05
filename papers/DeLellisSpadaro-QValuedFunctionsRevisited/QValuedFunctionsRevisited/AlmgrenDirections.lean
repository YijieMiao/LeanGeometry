module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

/-! # A finite family of directions for Almgren's embedding

De Lellis–Spadaro, *Q-valued functions revisited*, Lemma 2.3. The proof
uses compactness of tuples of directions and avoidance of finitely many
hyperplanes. Both the finite set and the positive constant precede the
quantifier over configurations.
-/

public section
namespace BoundaryMinimizers
open Set Metric
open scoped RealInnerProductSpace

private abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

private theorem local_direction {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Finite ι] [Nonempty ι] (v : ι → UnitSphere E) :
    ∃ e : UnitSphere E, ∃ a : ℝ, 0 < a ∧ ∀ i, a < |⟪(v i : E), (e : E)⟫| := by
  have hv (i : ι) : ‖(v i : E)‖ = 1 := mem_sphere_zero_iff_norm.mp (v i).property
  obtain ⟨w, hw⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i => (innerSL ℝ (v i : E)).toLinearMap) (fun i => by
      use (v i : E)
      change ⟪(v i : E), (v i : E)⟫ ≠ 0
      simp [hv])
  change ∀ i, ⟪(v i : E), w⟫ ≠ 0 at hw
  have hw' : w ≠ 0 := fun h => by simpa [h] using hw (Classical.arbitrary ι)
  let e : UnitSphere E := ⟨NormedSpace.normalize w,
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hw')⟩
  have he (i : ι) : 0 < |⟪(v i : E), (e : E)⟫| := by
    apply abs_pos.mpr
    change ⟪(v i : E), ‖w‖⁻¹ • w⟫ ≠ 0
    rw [real_inner_smul_right]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hw')) (hw i)
  obtain ⟨i, hi⟩ := Finite.exists_min (fun i => |⟪(v i : E), (e : E)⟫|)
  exact ⟨e, _ / 2, half_pos (he i), fun j => (half_lt_self (he i)).trans_le (hi j)⟩

/-- DLS Lemma 2.3, for a nonempty finite family of indices. -/
theorem exists_finset_directions (E ι : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [Nontrivial E] [Finite ι] [Nonempty ι] :
    ∃ a : ℝ, 0 < a ∧ ∃ Λ : Finset (sphere (0 : E) 1), ∀ v : ι → E,
      ∃ e ∈ Λ, ∀ i, a * ‖v i‖ ≤ |⟪v i, (e : E)⟫| := by
  classical
  let I := UnitSphere E × {a : ℝ // 0 < a}
  let U (k : I) : Set (ι → UnitSphere E) :=
    ⋂ i, {v | (k.2 : ℝ) < |⟪(v i : E), (k.1 : E)⟫|}
  have hO (k : I) : IsOpen (U k) := by
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt continuous_const
    exact ((continuous_subtype_val.comp (continuous_apply i)).inner continuous_const).abs
  have hC : univ ⊆ ⋃ k, U k := by
    intro v _
    obtain ⟨e, a, ha, h⟩ := local_direction v
    exact mem_iUnion.mpr ⟨(e, ⟨a, ha⟩), mem_iInter.mpr h⟩
  obtain ⟨K, hK⟩ := isCompact_univ.elim_finite_subcover U hO hC
  obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0)).mpr zero_le_one
  let e₀ : UnitSphere E := ⟨u, hu⟩
  have covers (v : ι → UnitSphere E) : ∃ k ∈ K, ∀ i, (k.2 : ℝ) < |⟪(v i : E), (k.1 : E)⟫| := by
    simpa [U] using hK (mem_univ v)
  obtain ⟨k₀, hk₀, _⟩ := covers (fun _ => e₀)
  obtain ⟨kmin, _, hmin⟩ := K.exists_min_image (fun k => (k.2 : ℝ)) ⟨k₀, hk₀⟩
  refine ⟨kmin.2, kmin.2.property, K.image Prod.fst, fun v => ?_⟩
  let w (i : ι) : UnitSphere E := if h : v i = 0 then e₀ else
    ⟨NormedSpace.normalize (v i), mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize h)⟩
  obtain ⟨k, hk, h⟩ := covers w
  refine ⟨k.1, Finset.mem_image_of_mem _ hk, fun i => ?_⟩
  by_cases hz : v i = 0
  · simp [hz]
  have hw : ‖v i‖ • (w i : E) = v i := by
    simpa only [w, dite_eq_right hz] using NormedSpace.norm_smul_normalize (v i)
  calc
    (kmin.2 : ℝ) * ‖v i‖ ≤ |⟪(w i : E), (k.1 : E)⟫| * ‖v i‖ :=
      mul_le_mul_of_nonneg_right ((hmin k hk).trans (h i).le) (norm_nonneg _)
    _ = |⟪‖v i‖ • (w i : E), (k.1 : E)⟫| := by
      rw [real_inner_smul_left, abs_mul, abs_norm, mul_comm]
    _ = _ := by rw [hw]

/-- Original Euclidean formulation with exactly Q² vectors. -/
theorem almgren_combinatorial_lemma (Q n : ℕ) [NeZero Q] [NeZero n] :
    ∃ a : ℝ, 0 < a ∧ ∃ Λ : Finset (sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      ∀ v : Fin (Q ^ 2) → EuclideanSpace ℝ (Fin n),
        ∃ e ∈ Λ, ∀ i, a * ‖v i‖ ≤ |⟪v i, (e : EuclideanSpace ℝ (Fin n))⟫| :=
  exists_finset_directions (EuclideanSpace ℝ (Fin n)) (Fin (Q ^ 2))

end BoundaryMinimizers
