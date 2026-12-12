module

public import LeanWorkspace.KAWA.LeviTransform
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-!
# Real closed (1,1) forms

Use coordinate two-forms on each chart of the given complex atlas. Imposing the
pullback identity on intersections makes this a global object. The zero outside
each open target is only a storage convention. No regularity is imposed there,
and all derivatives used below are taken on the open targets.
-/

public section
namespace KAWA
open Matrix Complex
open scoped ContDiff Manifold

variable (n : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

/-- One of the given coordinate charts of X. -/
abbrev Chart := {e : OpenPartialHomeomorph X V // e ∈ atlas V X}

/-- Real alternating two-forms in the given charts before imposing compatibility. -/
abbrev RawForm := Chart n X → V → (V [⋀^Fin 2]→L[ℝ] ℝ)

/-- The numerator in the definition of H¹˒¹ in §2.1. The Hermitian matrix has
antiholomorphic row index. We evaluate the real form on actual real tangent
vectors, giving the coefficient 2 in the imaginary-part formula. -/
@[expose] noncomputable def closedForms : Submodule ℝ (RawForm n X) where
  carrier := {w |
    (∀ e z, z ∉ e.val.target → w e z = 0) ∧
    (∀ e z, z ∈ e.val.target →
      ContDiffAt ℝ ∞ (w e) z ∧ extDeriv (w e) z = 0 ∧
      ∃ A : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian ∧
        ∀ u v : V, w e z ![u,v] = 2 * (star u ⬝ᵥ (A *ᵥ v)).im) ∧
    (∀ e f z, z ∈ e.val.target → e.val.symm z ∈ f.val.source → ∀ u v : V,
      w e z ![u,v] = w f (f.val (e.val.symm z))
        ![fderiv ℂ (f.val ∘ e.val.symm) z u, fderiv ℂ (f.val ∘ e.val.symm) z v])}
  zero_mem' := by
    refine ⟨fun _ _ _ => rfl, ?_, fun _ _ _ _ _ _ _ => rfl⟩
    intro e z _
    refine ⟨contDiffAt_const, ?_, 0, isHermitian_zero, ?_⟩
    · simpa only [Pi.zero_apply, zero_smul] using extDeriv_smul (x := z) (0 : ℝ) ((0 : RawForm n X) e)
    · intro u v
      simp
  add_mem' := by
    intro w b hw hb
    refine ⟨?_, ?_, ?_⟩
    · intro e z hz
      simp only [Pi.add_apply, hw.1 e z hz, hb.1 e z hz, add_zero]
    · intro e z hz
      obtain ⟨h, d, A, hA, a⟩ := hw.2.1 e z hz
      obtain ⟨h', d', B, hB, b'⟩ := hb.2.1 e z hz
      refine ⟨h.add h', ?_, A + B, hA.add hB, ?_⟩
      · rw [Pi.add_apply, extDeriv_add (h.differentiableAt (by simp))
          (h'.differentiableAt (by simp)), d, d', add_zero]
      · intro u v
        simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, a, b', add_mulVec,
          dotProduct_add, Complex.add_im, mul_add]
    · intro e f z h k u v
      simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, hw.2.2 e f z h k,
        hb.2.2 e f z h k]
  smul_mem' := by
    intro c w hw
    refine ⟨?_, ?_, ?_⟩
    · intro e z hz
      simp only [Pi.smul_apply, hw.1 e z hz, smul_zero]
    · intro e z hz
      obtain ⟨h, d, A, hA, a⟩ := hw.2.1 e z hz
      refine ⟨h.const_smul c, ?_, c • A, hA.smul (by exact star_trivial c), ?_⟩
      · rw [Pi.smul_apply, extDeriv_smul, d, smul_zero]
      · intro u v
        simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, a, smul_mulVec,
          dotProduct_smul, Complex.smul_im, smul_eq_mul]
        ring
    · intro e f z h k u v
      simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, hw.2.2 e f z h k]

end KAWA
