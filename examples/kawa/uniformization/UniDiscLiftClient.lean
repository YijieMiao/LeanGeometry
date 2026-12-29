import UniDiscLift
import Mathlib.Util.AssertNoSorry

/-! # Analytic local right inverses to the disk quotient map -/

noncomputable section
namespace KAWA.Uni
open Set Filter IsManifold KAWA.Disc
open scoped Topology Manifold ContDiff
local notation "V" => (Fin 1 → ℂ)
local notation "J" => 𝓘(ℂ,V)
local notation "C" => 𝓘(ℂ)
local notation "U" => unitOpenDisk
set_option maxHeartbeats 1100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable (Γ : Type*) [Group Γ] [MulAction Γ Domain] [ContinuousConstSMul Γ Domain]
  [ProperlyDiscontinuousSMul Γ Domain] [IsCancelSMul Γ Domain]
  [IsManifold J ω (Surface Γ)]

example : ContMDiff C J ω
    (fun x : ↥U ↦ (Quotient.mk (MulAction.orbitRel Γ Domain) x : Surface Γ)) :=
  disk_mk Γ

example (y : Surface Γ) :
    ∃ s : Surface Γ → ↥U, ContMDiffAt J C ω s y ∧
      ContMDiffAt J J ω (fun z ↦ Quotient.mk (MulAction.orbitRel Γ Domain) (s z)) y ∧
      ∀ᶠ z in 𝓝 y, Quotient.mk (MulAction.orbitRel Γ Domain) (s z) = z := by
  obtain ⟨s,hd,he⟩ := disk_section Γ y
  exact ⟨s,hd,(disk_mk Γ _).comp y hd,he⟩

end KAWA.Uni

assert_no_sorry KAWA.Uni.disk_mk
assert_no_sorry KAWA.Uni.disk_section

#print axioms KAWA.Uni.disk_mk
#print axioms KAWA.Uni.disk_section
