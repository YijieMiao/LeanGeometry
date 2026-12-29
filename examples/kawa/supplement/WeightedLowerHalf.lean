module

public import WeightedLowerProduct

/-!
# Half-Hölder control from the lower jets of the localized field

All bounds involving the uncut field are required only on S. The global
hypothesis concerns a field V agreeing spatially near every point of S
with χ² u. In particular V may be a zero extension from a local chart.
-/

public section
namespace KAWA.Cutoff
open Set Filter
open scoped NNReal Topology
open DifferentialGeometry.Analysis.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {T B M C : ℝ≥0} {S : Set (ParabolicPoint E)} {χ : ℝ → E → ℝ} {u V W : ℝ → E → F}
local notation "J" => Icc (0 : ℝ) (T : ℝ)
local notation "Q" => parabolicCylinder J (univ : Set E)

/-- When the localized Hessian and time derivative are bounded by C,
the half-weight gradient has a full parabolic Hölder bound whose dependence
on C is through a square root. Both time endpoints are included. -/
theorem half_gradient_of_bounded_localization
    (hs : S ⊆ Q)
    (he : ∀ p ∈ S, V p.time =ᶠ[𝓝 p.space] fun y ↦ χ p.time y ^ 2 • u p.time y)
    (h : ∀ p ∈ Q, ContDiffAt ℝ 2 (V p.time) p.space ∧
      HasDerivWithinAt (fun t ↦ V t p.space) (W p.time p.space) J p.time ∧
      ‖fderiv ℝ (fderiv ℝ (V p.time)) p.space‖ ≤ C ∧ ‖W p.time p.space‖ ≤ C)
    (hd : ∀ p ∈ S, DifferentiableAt ℝ (χ p.time) p.space ∧
      DifferentiableAt ℝ (u p.time) p.space)
    (hc : ∀ p ∈ S, χ p.time p.space ∈ Icc (0 : ℝ) 1)
    (hD : ∀ p ∈ S, ‖fderiv ℝ (χ p.time) p.space‖ ≤ B)
    (hu : ∀ p ∈ S, ‖u p.time p.space‖ ≤ M)
    (hDu : ∀ p ∈ S, ‖fderiv ℝ (u p.time) p.space‖ ≤ M)
    (hχ : LipschitzOnWith B (fun p ↦ χ p.time p.space) S)
    (hχ' : LipschitzOnWith B (fun p ↦ fderiv ℝ (χ p.time) p.space) S)
    (hU : LipschitzOnWith M (fun p ↦ u p.time p.space) S) :
    Controlled (1/2) (M + NNReal.sqrt (2*M*(5*C + 2*(B*B+2*B)*M + B*M))) S
      (fun p ↦ χ p.time p.space • fderiv ℝ (u p.time) p.space) := by
  apply half_weight_control (χ := fun p ↦ χ p.time p.space)
    (f := fun p ↦ fderiv ℝ (u p.time) p.space) hc hDu hχ
  apply weighted_gradient_lipschitz hd hc hD hu hχ hχ' hU
  intro p hp q hq
  dsimp only
  rw [← (he p hp).fderiv_eq,← (he q hq).fderiv_eq]
  exact whole_gradient_lipschitz h (hs hp) (hs hq)

end KAWA.Cutoff
