module

public import DiscAtlas
public import DiscDescent

/-!
# The hyperbolic metric on a compact disk quotient

KAWA Example 3.14. Pull the Poincaré metric down through the local disk
coordinates and compute the Ricci form in the normalisation of the lecture.
-/

public section
noncomputable section
namespace KAWA.Disc
open Set
open scoped Manifold ContDiff
local notation "V" => (Fin 1 → ℂ)
local notation "B" => Metric.ball (0 : ℂ) 1
variable (Γ : Type*) [Group Γ] [MulAction Γ Domain]
  [ProperlyDiscontinuousSMul Γ Domain] [CompactSpace (Surface Γ)]

theorem metric [ContinuousConstSMul Γ Domain] [IsCancelSMul Γ Domain]
    (hh : ∀ g : Γ, DifferentiableOn ℂ (action g) B) :
    letI := manifold Γ hh
    ∃ (b : ↥(closedForms 1 (Surface Γ))) (hb : IsKahler b),
      (∀ (e : Chart 1 (Surface Γ)) z, z ∈ e.val.target →
        b.val e z = -localDDC (fun y : V ↦ Real.log (1 - ‖y 0‖ ^ 2)) z) ∧
      (∀ (e : Chart 1 (Surface Γ)) z, z ∈ e.val.target →
        metricMatrix b e z 0 0 = (((1 - ‖z 0‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ)) ∧
      ricciForm b hb = (-2 : ℝ) • b := by
  let := manifold Γ hh
  exact exists_disc_metric (target Γ) (transition Γ hh)

/-- For a torsion-free group we derive freeness of the action from proper
discontinuity. Holomorphicity gives continuity in the disk topology. -/
theorem metric_of_torsionFree [IsMulTorsionFree Γ]
    (hh : ∀ g : Γ, DifferentiableOn ℂ (action g) B) :
    letI := continuous_action Γ hh
    letI := free Γ
    letI := manifold Γ hh
    ∃ (b : ↥(closedForms 1 (Surface Γ))) (hb : IsKahler b),
      (∀ (e : Chart 1 (Surface Γ)) z, z ∈ e.val.target →
        b.val e z = -localDDC (fun y : V ↦ Real.log (1 - ‖y 0‖ ^ 2)) z) ∧
      (∀ (e : Chart 1 (Surface Γ)) z, z ∈ e.val.target →
        metricMatrix b e z 0 0 = (((1 - ‖z 0‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ)) ∧
      ricciForm b hb = (-2 : ℝ) • b := by
  let := continuous_action Γ hh
  let := free Γ
  exact metric Γ hh

end KAWA.Disc
