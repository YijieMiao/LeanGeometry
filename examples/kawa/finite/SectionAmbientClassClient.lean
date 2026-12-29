module

import SectionAmbientClass
import SectionLocalAnalytic
import Mathlib.Util.AssertNoSorry

/-! # Independent applications of the exceptional curve mass calculations -/

noncomputable section
namespace KAWA.Ruled
open Set Filter IsManifold
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
local notation "J" => 𝓘(ℂ, V)
open MeasureTheory Matrix
open scoped ComplexOrder ENNReal
local notation "P" => OnePoint ℂ
local notation "U" => (Fin 1 → ℂ)
variable {q : ↥(closedForms 2 Surface)}
set_option maxHeartbeats 1150000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example : interior (range exceptional) = ∅ := exceptional_interior_empty

section Adapted
variable {e : OpenPartialHomeomorph Surface V} (he : e ∈ maximalAtlas J ω Surface)
  (hA : ∀ x ∈ e.source, x ∈ range exceptional ↔ e x 1 = 0)
  (f : Chart 2 Surface) {ξ : ℂ} (hz : curveAxis ξ ∈ e.target)
  (hx : e.symm (curveAxis ξ) ∈ f.val.source)
  (hentry : ∀ (i : Bool) (z : V), z 1 = 0 → metricMatrix q (chart i false) z 0 0 = 0)

include hentry he hA hz hx in
example : curveDensity q e f ξ = 0 :=
  exceptional_density_zero_of_entry hentry he hA f hz hx

include hentry in
example : regularMass q (range exceptional) = 0 :=
  exceptional_zero_mass_of_entry hentry

include he hA hz hx in
example : curveDensity ((2 * Real.pi)⁻¹ • ambientForm) e f ξ = 0 :=
  exceptional_density_zero he hA f hz hx

example : regularMass ((2 * Real.pi)⁻¹ • ambientForm) (range exceptional) = 0 :=
  exceptional_zero_mass

end Adapted

example (e : Chart 2 Surface) {y : V} (hy : y ∈ e.val.target) :
    (metricMatrix ((2 * Real.pi)⁻¹ • ambientForm) e y).PosSemidef :=
  normalized_ambient_semipositive e hy

example {X : Type*} [TopologicalSpace X] [ChartedSpace U X]
    [IsManifold 𝓘(ℂ,U) ω X] [T2Space X] [CompactSpace X]
    {a₀ p : ↥(closedForms 1 X)} (h : IsKahler a₀)
    (hp : ∀ (e : Chart 1 X) y, y ∈ e.val.target → 0 ≤ metricMatrix p e y 0 0)
    (hi : topPowerIntegral h p = 0) (e : Chart 1 X) {y : U} (hy : y ∈ e.val.target) :
    metricMatrix p e y 0 0 = 0 :=
  curve_coefficient_zero h hp hi e hy

variable (hq : ∀ (f : Chart 2 Surface) y, y ∈ f.val.target → (metricMatrix q f y).PosSemidef)

include hq in
example (hi : period false q = 0) (i : Bool) (y : V) (hy : y 1 = 0) :
    metricMatrix q (chart i false) y 0 0 = 0 :=
  exceptional_entry_zero_of_period hq hi i y hy

include hq in
example (hi : period false q = 0) : regularMass q (range exceptional) = 0 :=
  exceptional_zero_mass_of_period hq hi

include hq in
example (hc : classOf 2 Surface q = a) : regularMass q (range exceptional) = 0 :=
  exceptional_zero_mass_of_class hq hc

include hq in
example (hc : classOf 2 Surface q = classOf 2 Surface ((2 * Real.pi)⁻¹ • ambientForm)) :
    range exceptional ⊆ surfaceNullLocus q := by
  rw [map_smul] at hc
  have hnt : (range exceptional).Nontrivial := by
    obtain ⟨x,y,hne⟩ := exists_pair_ne P
    exact ⟨_,mem_range_self x,_,mem_range_self y,embedding_exceptional.injective.ne hne⟩
  exact fun _ hx ↦ ⟨range exceptional,exceptional_irreducible,hnt,
    exceptional_zero_mass_of_class hq hc,hx⟩

example : ∃ p : ↥(closedForms 2 Surface), classOf 2 Surface p = a ∧
    (∀ (f : Chart 2 Surface) z, z ∈ f.val.target → (metricMatrix p f z).PosSemidef) ∧
    regularMass p (range exceptional) = 0 :=
  ⟨_,by rw [map_smul]; rfl,fun e _ hz ↦ normalized_ambient_semipositive e hz,exceptional_zero_mass⟩

assert_no_sorry exceptional_interior_empty
#print axioms exceptional_interior_empty
assert_no_sorry exceptional_density_zero_of_entry
#print axioms exceptional_density_zero_of_entry
assert_no_sorry exceptional_zero_mass_of_entry
#print axioms exceptional_zero_mass_of_entry
assert_no_sorry exceptional_density_zero
#print axioms exceptional_density_zero
assert_no_sorry exceptional_zero_mass
#print axioms exceptional_zero_mass
assert_no_sorry normalized_ambient_semipositive
#print axioms normalized_ambient_semipositive
assert_no_sorry curve_coefficient_zero
#print axioms curve_coefficient_zero
assert_no_sorry exceptional_entry_zero_of_period
#print axioms exceptional_entry_zero_of_period
assert_no_sorry exceptional_zero_mass_of_period
#print axioms exceptional_zero_mass_of_period
assert_no_sorry exceptional_zero_mass_of_class
#print axioms exceptional_zero_mass_of_class

end KAWA.Ruled
