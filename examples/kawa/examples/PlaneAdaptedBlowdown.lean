module

public import PlaneAdapted
public import Mathlib.Topology.LocalAtTarget

/-!
# Blowdown at any specified center away from any specified line

The same compact analytic incidence surface represents the blowup at p
after postcomposition by the chosen automorphism. The construction keeps
the exceptional divisor fixed and identifies the line section with the
inverse image of the chosen projective line.
-/

public section
noncomputable section
namespace KAWA.Plane
open Set Projectivization Filter
open scoped LinearAlgebra.Projectivization Topology Manifold ContDiff
local notation "V" => (Fin 2 → ℂ)
local notation "W" => (Fin 3 → ℂ)
local notation "Q" => ℙ ℂ (Fin 2 → ℂ)
local notation "R" => ℙ ℂ (Fin 3 → ℂ)
local notation "P" => OnePoint ℂ
local notation "U" => (Fin 1 → ℂ)
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
local notation "S" => Ruled.Surface
local notation "Λ₂" => (V [⋀^Fin 2]→L[ℝ] ℝ)

variable (p : Space) (ℓ : W →ₗ[ℂ] ℂ) (h : ℓ p.rep ≠ 0)

@[expose] def adaptedBlowdown : S → Space := automorphism (adapt p ℓ h) ∘ Ruled.blowdown

theorem adaptedBlowdown_contMDiff :
    ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ω (adaptedBlowdown p ℓ h) :=
  (automorphism_contMDiff _).comp blowdown_contMDiff

theorem adaptedBlowdown_surjective : Function.Surjective (adaptedBlowdown p ℓ h) :=
  (automorphism (adapt p ℓ h)).surjective.comp Ruled.blowdown_surjective

theorem adaptedBlowdown_center_iff (x : S) :
    adaptedBlowdown p ℓ h x = p ↔ Ruled.blowdown x = Ruled.center := by
  have he := (automorphism (adapt p ℓ h)).injective.eq_iff
    (a := Ruled.blowdown x) (b := Ruled.center)
  rw [adapt_center] at he
  exact he

theorem adaptedBlowdown_exceptional :
    adaptedBlowdown p ℓ h ⁻¹' {p} = range Ruled.exceptional := by
  rw [Ruled.range_exceptional]
  exact Set.ext (adaptedBlowdown_center_iff p ℓ h)

theorem adaptedBlowdown_hyperplane :
    adaptedBlowdown p ℓ h ⁻¹' {x | ℓ x.rep = 0} = range Ruled.hyperplane := by
  rw [Ruled.range_hyperplane]
  exact Set.ext fun y ↦ adapt_hyperplane_iff p ℓ h (Ruled.blowdown y)

theorem adaptedBlowdown_line :
    adaptedBlowdown p ℓ h ∘ Ruled.hyperplane = automorphism (adapt p ℓ h) ∘ line := rfl

theorem adaptedLine_contMDiff :
    ContMDiff 𝓘(ℂ,U) 𝓘(ℂ,V) ω (adaptedBlowdown p ℓ h ∘ Ruled.hyperplane) :=
  (automorphism_contMDiff _).comp line_contMDiff

theorem adaptedLine_embedding :
    Topology.IsClosedEmbedding (adaptedBlowdown p ℓ h ∘ Ruled.hyperplane) :=
  (automorphism (adapt p ℓ h)).isClosedEmbedding.comp line_embedding

theorem adaptedBlowdown_injective_off_center (x y : S)
    (hx : adaptedBlowdown p ℓ h x ≠ p) (he : adaptedBlowdown p ℓ h x = adaptedBlowdown p ℓ h y) :
    x = y :=
  Ruled.blowdown_injective_off_center x y (fun eq ↦ hx ((adaptedBlowdown_center_iff p ℓ h x).mpr eq))
    ((automorphism (adapt p ℓ h)).injective he)

/-- Outside the exceptional divisor, the adapted blowdown admits a continuous inverse. -/
@[expose] def adaptedPunctured : ↥(adaptedBlowdown p ℓ h ⁻¹' {p}ᶜ) ≃ₜ ↥({p}ᶜ : Set Space) := by
  have hc := (adaptedBlowdown_contMDiff p ℓ h).continuous
  refine (Equiv.ofBijective (({p}ᶜ : Set Space).restrictPreimage (adaptedBlowdown p ℓ h)) ?_
    ).toHomeomorphOfContinuousClosed hc.restrictPreimage (hc.isClosedMap.restrictPreimage _)
  constructor
  · intro x y he
    exact Subtype.ext (adaptedBlowdown_injective_off_center p ℓ h _ _ x.property
      (congrArg Subtype.val he))
  intro y
  obtain ⟨x,hx⟩ := adaptedBlowdown_surjective p ℓ h y.val
  refine ⟨⟨x,?_⟩,Subtype.ext hx⟩
  exact fun he ↦ y.property (hx.symm.trans he)

theorem adaptedPunctured_apply (x : ↥(adaptedBlowdown p ℓ h ⁻¹' {p}ᶜ)) :
    (adaptedPunctured p ℓ h x).val = adaptedBlowdown p ℓ h x.val := rfl

end KAWA.Plane
