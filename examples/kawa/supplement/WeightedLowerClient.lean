module

public import WeightedLowerHalf
import Mathlib.Util.AssertNoSorry

/-!
# Independent closed-cylinder and cutoff tests
-/

public section
namespace KAWA.WeightedLowerClient
open Set Filter Cutoff
open scoped NNReal Topology
open DifferentialGeometry.Analysis.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B C L M T : ℝ≥0}
    {S : Set (ParabolicPoint E)} {U V W : ℝ → E → F} {a : ℝ → E → ℝ}
local notation "I" => Icc (0 : ℝ) (T : ℝ)
local notation "P" => parabolicCylinder I (univ : Set E)

example (h : ∀ p ∈ P, ContDiffAt ℝ 2 (V p.time) p.space ∧
    HasDerivWithinAt (fun t ↦ V t p.space) (W p.time p.space) I p.time ∧
    ‖fderiv ℝ (fderiv ℝ (V p.time)) p.space‖ ≤ C ∧ ‖W p.time p.space‖ ≤ C) :
    LipschitzOnWith (5*C) (fun p ↦ fderiv ℝ (V p.time) p.space) P :=
  whole_gradient_lipschitz h

example (h : ∀ p ∈ P, ContDiffAt ℝ 2 (V p.time) p.space ∧
    HasDerivWithinAt (fun t ↦ V t p.space) (W p.time p.space) I p.time ∧
    ‖V p.time p.space‖ ≤ C ∧ ‖fderiv ℝ (V p.time) p.space‖ ≤ C ∧
    ‖fderiv ℝ (fderiv ℝ (V p.time)) p.space‖ ≤ C ∧ ‖W p.time p.space‖ ≤ C) :
    LipschitzOnWith (5*C) (lower V) P :=
  whole_lower_lipschitz h

example {b : E → ℝ} {f : E → F} {x : E} (hb : DifferentiableAt ℝ b x)
    (hf : DifferentiableAt ℝ f x) :
    b x ^ 2 • fderiv ℝ f x = fderiv ℝ (fun z ↦ b z ^ 2 • f z) x -
      (2 : ℝ) • (b x • (fderiv ℝ b x).smulRight (f x)) :=
  squared_cutoff_gradient hb hf

example (hd : ∀ p ∈ S, DifferentiableAt ℝ (a p.time) p.space ∧
      DifferentiableAt ℝ (U p.time) p.space)
    (ha : ∀ p ∈ S, a p.time p.space ∈ Icc (0 : ℝ) 1)
    (hDa : ∀ p ∈ S, ‖fderiv ℝ (a p.time) p.space‖ ≤ B)
    (hU : ∀ p ∈ S, ‖U p.time p.space‖ ≤ M)
    (hl : LipschitzOnWith B (fun p ↦ a p.time p.space) S)
    (hl' : LipschitzOnWith B (fun p ↦ fderiv ℝ (a p.time) p.space) S)
    (hu : LipschitzOnWith M (fun p ↦ U p.time p.space) S)
    (hv : LipschitzOnWith L (fun p ↦ fderiv ℝ (fun z ↦ a p.time z ^ 2 • U p.time z)
      p.space) S) :
    LipschitzOnWith (L + 2 * (B*B + 2*B) * M)
      (fun p ↦ a p.time p.space ^ 2 • fderiv ℝ (U p.time) p.space) S :=
  weighted_gradient_lipschitz hd ha hDa hU hl hl' hu hv

example (hs : S ⊆ P)
    (he : ∀ p ∈ S, V p.time =ᶠ[𝓝 p.space] fun z ↦ a p.time z ^ 2 • U p.time z)
    (hv : ∀ p ∈ P, ContDiffAt ℝ 2 (V p.time) p.space ∧
      HasDerivWithinAt (fun t ↦ V t p.space) (W p.time p.space) I p.time ∧
      ‖fderiv ℝ (fderiv ℝ (V p.time)) p.space‖ ≤ C ∧ ‖W p.time p.space‖ ≤ C)
    (hd : ∀ p ∈ S, DifferentiableAt ℝ (a p.time) p.space ∧
      DifferentiableAt ℝ (U p.time) p.space)
    (ha : ∀ p ∈ S, a p.time p.space ∈ Icc (0 : ℝ) 1)
    (hDa : ∀ p ∈ S, ‖fderiv ℝ (a p.time) p.space‖ ≤ B)
    (hU : ∀ p ∈ S, ‖U p.time p.space‖ ≤ M)
    (hDU : ∀ p ∈ S, ‖fderiv ℝ (U p.time) p.space‖ ≤ M)
    (hl : LipschitzOnWith B (fun p ↦ a p.time p.space) S)
    (hl' : LipschitzOnWith B (fun p ↦ fderiv ℝ (a p.time) p.space) S)
    (hu : LipschitzOnWith M (fun p ↦ U p.time p.space) S) :
    Controlled (1/2) (M + NNReal.sqrt (2*M*(5*C + 2*(B*B+2*B)*M + B*M))) S
      (fun p ↦ a p.time p.space • fderiv ℝ (U p.time) p.space) :=
  half_gradient_of_bounded_localization hs he hv hd ha hDa hU hDU hl hl' hu

/-- An actual two-face estimate with the point at time T at arbitrary
spatial distance from the point on the initial face. -/
example (h : ∀ p ∈ P, ContDiffAt ℝ 2 (V p.time) p.space ∧
    HasDerivWithinAt (fun t ↦ V t p.space) (W p.time p.space) I p.time ∧
    ‖fderiv ℝ (fderiv ℝ (V p.time)) p.space‖ ≤ C ∧ ‖W p.time p.space‖ ≤ C)
    (x y : E) :
    dist (fderiv ℝ (V 0) x) (fderiv ℝ (V T) y) ≤
      5 * (C : ℝ) * max (Real.sqrt T) (dist x y) := by
  have hd := (whole_gradient_lipschitz h).dist_le_mul
    (parabolicPoint 0 x) ⟨left_mem_Icc.mpr T.coe_nonneg,mem_univ _⟩
    (parabolicPoint T y) ⟨right_mem_Icc.mpr T.coe_nonneg,mem_univ _⟩
  rw [dist_parabolicPoint,zero_sub,abs_neg,abs_of_nonneg T.coe_nonneg,
    ← Real.sqrt_eq_rpow,NNReal.coe_mul,NNReal.coe_ofNat] at hd
  exact hd

end KAWA.WeightedLowerClient

assert_no_sorry KAWA.Cutoff.whole_gradient_lipschitz
#print axioms KAWA.Cutoff.whole_gradient_lipschitz
assert_no_sorry KAWA.Cutoff.whole_lower_lipschitz
#print axioms KAWA.Cutoff.whole_lower_lipschitz
assert_no_sorry KAWA.Cutoff.squared_cutoff_gradient
#print axioms KAWA.Cutoff.squared_cutoff_gradient
assert_no_sorry KAWA.Cutoff.weighted_gradient_lipschitz
#print axioms KAWA.Cutoff.weighted_gradient_lipschitz
assert_no_sorry KAWA.Cutoff.half_gradient_of_bounded_localization
#print axioms KAWA.Cutoff.half_gradient_of_bounded_localization
