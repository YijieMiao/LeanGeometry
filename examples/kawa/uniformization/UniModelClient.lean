module

import UniModel
import Mathlib.Util.AssertNoSorry

/-! # Replacing singleton-vector charts by scalar charts without changing points -/

noncomputable section
namespace KAWA.Uni
open Set Filter IsManifold
open scoped Topology Manifold ContDiff
local notation "V" => (Fin 1 → ℂ)
local notation "J" => 𝓘(ℂ,V)
local notation "C" => 𝓘(ℂ)
set_option maxHeartbeats 1100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable (M : Type*) [TopologicalSpace M] [ChartedSpace V M] [IsManifold J ω M]

example : letI := scalarCharted M
          IsManifold C ω M := scalarManifold M

example : letI := scalarCharted M
          ∃ g : Diffeomorph J C M M ω, (∀ x, g x = x) ∧ (∀ x, g.symm x = x) := by
  let := scalarCharted M
  exact ⟨scalarEquiv M,fun _ ↦ rfl,fun _ ↦ rfl⟩

example (N : Type*) [TopologicalSpace N] [ChartedSpace V N] [IsManifold J ω N]
    [ChartedSpace ℂ N] [IsManifold C ω N] (hn : compatible N)
    (g : letI := scalarCharted M
         Diffeomorph C C M N ω) :
    letI := scalarCharted M
    ∃ f : Diffeomorph J J M N ω, (∀ x, f x = g x) ∧ (∀ x, f.symm x = g.symm x) :=
  ⟨convertScalar hn g,convertScalar_apply hn g,fun _ ↦ rfl⟩

assert_no_sorry KAWA.Uni.scalar
assert_no_sorry KAWA.Uni.scalar_apply
assert_no_sorry KAWA.Uni.scalar_symm_apply
assert_no_sorry KAWA.Uni.scalarCharted
assert_no_sorry KAWA.Uni.scalarManifold
assert_no_sorry KAWA.Uni.compatible
assert_no_sorry KAWA.Uni.to_scalar_smooth
assert_no_sorry KAWA.Uni.from_scalar_smooth
assert_no_sorry KAWA.Uni.changeModel
assert_no_sorry KAWA.Uni.scalar_compatible
assert_no_sorry KAWA.Uni.scalarEquiv
assert_no_sorry KAWA.Uni.convertScalar
assert_no_sorry KAWA.Uni.convertScalar_apply

#print axioms KAWA.Uni.scalar
#print axioms KAWA.Uni.scalar_apply
#print axioms KAWA.Uni.scalar_symm_apply
#print axioms KAWA.Uni.scalarCharted
#print axioms KAWA.Uni.scalarManifold
#print axioms KAWA.Uni.compatible
#print axioms KAWA.Uni.to_scalar_smooth
#print axioms KAWA.Uni.from_scalar_smooth
#print axioms KAWA.Uni.changeModel
#print axioms KAWA.Uni.scalar_compatible
#print axioms KAWA.Uni.scalarEquiv
#print axioms KAWA.Uni.convertScalar
#print axioms KAWA.Uni.convertScalar_apply

end KAWA.Uni
