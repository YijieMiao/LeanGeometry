module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Upper semicontinuous representatives of negative kernel potentials

Keep the infinite values of the nonnegative integrated kernel until the
pointwise upper semicontinuous representative has been chosen.
-/

public section
namespace KAWA.Yau
open scoped ENNReal

/-- The potential is the continuous correction minus twice the integrated
kernel. The infinite values of the kernel correspond exactly to poles. -/
theorem upper_representative {X : Type*} [TopologicalSpace X]
    (P : X → ℝ≥0∞) (hP : LowerSemicontinuous P) (g : X → ℝ) (hg : Continuous g) :
    ∃ ψ : X → EReal, UpperSemicontinuous ψ ∧ (∀ x, ψ x ≠ ⊤) ∧
      (∀ x, ψ x = ⊥ ↔ P x = ⊤) ∧
      ∀ x, P x ≠ ⊤ → (ψ x).toReal = g x - 2 * (P x).toReal := by
  let F (x : X) : EReal := -((P x + P x : ℝ≥0∞) : EReal)
  have hF : UpperSemicontinuous F :=
    continuous_neg.comp_lowerSemicontinuous_antitone
      (continuous_coe_ennreal_ereal.comp_lowerSemicontinuous (hP.add hP)
        EReal.coe_ennreal_strictMono.monotone) EReal.neg_strictAnti.antitone
  have htop (x : X) : F x ≠ ⊤ :=
    mt EReal.neg_eq_top_iff.mp (EReal.coe_ennreal_ne_bot _)
  have hbot (x : X) : F x = ⊥ ↔ P x = ⊤ := by
    simp only [F, EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff, ENNReal.add_eq_top, or_self]
  refine ⟨fun x ↦ (g x : EReal) + F x, ?_, ?_, ?_, ?_⟩
  · exact (continuous_coe_real_ereal.comp hg).upperSemicontinuous.add' hF fun x ↦
      EReal.continuousAt_add (.inl (EReal.coe_ne_top (g x))) (.inl (EReal.coe_ne_bot (g x)))
  · exact fun x ↦ (EReal.add_ne_top_iff_ne_top_right (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).mpr
      (htop x)
  · intro x
    rw [EReal.add_eq_bot_iff, hbot, or_iff_right (EReal.coe_ne_bot _)]
  · intro x hx
    rw [EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) (htop x)
      (mt (hbot x).mp hx), EReal.toReal_coe]
    simp only [F, EReal.toReal_neg_eq, EReal.toReal_coe_ennreal, ENNReal.toReal_add hx hx, two_mul,
      sub_eq_add_neg]

end KAWA.Yau
