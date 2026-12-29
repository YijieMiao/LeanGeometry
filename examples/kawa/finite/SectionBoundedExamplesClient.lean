module

import SectionBoundedExamples
import Mathlib.Util.AssertNoSorry

/-! # Clients for semipositivity, including scalar estimates on the one-point blowup -/

noncomputable section
namespace KAWA
open Set Filter Matrix
open scoped ContDiff Manifold Topology ENNReal ComplexOrder
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
section General
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {q β : ↥(closedForms n X)} {c : H11 n X}

example : HasSemipositiveRepresentative n X c ↔
    ∃ p : ↥(closedForms n X), classOf n X p = c ∧ ∀ (f : Chart n X) y, y ∈ f.val.target →
      ∀ u : Fin n → ℂ, 0 ≤ p.val f y ![u,Complex.I • u] := Iff.rfl

example (hq : IsKahler q) (h : HasSemipositiveRepresentative n X (classOf n X β)) :
    HasBoundedPotential q β :=
  HasSemipositiveRepresentative.bounded hq h

example (hq : IsKahler q) (h : HasSemipositiveRepresentative n X c) :
    IsNef n X c := HasSemipositiveRepresentative.nef hq h

example {τ : ℝ} (hq : IsKahler q) (ht : 0 < τ)
    (h : HasSemipositiveRepresentative n X
      (classOf n X q - (2 * Real.pi * τ) • firstChernClass q hq)) :
    ScalarPotentialLower q hq τ :=
  scalar_lower_of_semipositive hq ht h

example (L : H11 n X →ₗ[ℝ] ↥(closedForms n X)) (he : ∀ p, classOf n X (L p) = p)
    (hk : ∀ p ∈ kahlerCone n X, IsKahler (L p)) (hn : IsNef n X c) :
    HasSemipositiveRepresentative n X c :=
  semipositive_of_linear_section L he hk hn

example (h : ∀ p : H11 n X, IsNef n X p → HasSemipositiveRepresentative n X p) :
    (∀ (p : ↥(closedForms n X)) (hp : IsKahler p) (S : ℝ), 0 < S →
      ScalarPotentialLower p hp S) ∧
    (∀ (p : ↥(closedForms n X)), IsKahler p → ∀ α : ↥(closedForms n X),
      IsNef n X (classOf n X α) → HasBoundedPotential p α) :=
  potential_bounds_of_semipositive_nef h

end General

section Curves
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin 1 → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω Y] [T2Space Y] [CompactSpace Y]

example (p : H11 1 Y) (hp : IsNef 1 Y p) : HasSemipositiveRepresentative 1 Y p :=
  curve_semipositive_of_nef p hp

example :
    (∀ (p : ↥(closedForms 1 Y)) (hp : IsKahler p) (S : ℝ), 0 < S →
      ScalarPotentialLower p hp S) ∧
    (∀ (p : ↥(closedForms 1 Y)), IsKahler p → ∀ α : ↥(closedForms 1 Y),
      IsNef 1 Y (classOf 1 Y α) → HasBoundedPotential p α) :=
  curve_potential_bounds

end Curves

local notation "Z" => (OnePoint ℂ × OnePoint ℂ)

example (p : H11 2 Z) (hp : IsNef 2 Z p) : HasSemipositiveRepresentative 2 Z p :=
  SphereProduct.product_semipositive_of_nef p hp

example :
    (∀ (p : ↥(closedForms 2 Z)) (hp : IsKahler p) (S : ℝ), 0 < S →
      ScalarPotentialLower p hp S) ∧
    (∀ (p : ↥(closedForms 2 Z)), IsKahler p → ∀ α : ↥(closedForms 2 Z),
      IsNef 2 Z (classOf 2 Z α) → HasBoundedPotential p α) :=
  SphereProduct.product_potential_bounds

open Ruled

example (p : H11 2 Surface) (hp : IsNef 2 Surface p) : HasSemipositiveRepresentative 2 Surface p :=
  blowup_semipositive_of_nef p hp

example :
    (∀ (p : ↥(closedForms 2 Surface)) (hp : IsKahler p) (S : ℝ), 0 < S →
      ScalarPotentialLower p hp S) ∧
    (∀ (p : ↥(closedForms 2 Surface)), IsKahler p → ∀ α : ↥(closedForms 2 Surface),
      IsNef 2 Surface (classOf 2 Surface α) → HasBoundedPotential p α) :=
  blowup_potential_bounds

local notation "V" => (Fin 2 → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ,V), Surface; 𝓘(ℝ,ℝ), ℝ⟯

example (q α : ↥(closedForms 2 Surface)) (hq : IsKahler q)
    (hn : IsNef 2 Surface (classOf 2 Surface α)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ η : FunR,
      (∀ (e : Chart 2 Surface) z, z ∈ e.val.target → ∀ v : V,
        -ε * q.val e z ![v,Complex.I • v] ≤ (α + ddC 2 Surface η).val e z ![v,Complex.I • v]) ∧
      (⨆ x : Surface, |η x|) ≤ C :=
  blowup_potential_bounds.2 q hq α hn

example (q : ↥(closedForms 2 Surface)) (hq : IsKahler q) (T : ℝ) (hT : 0 < T)
    (Ω : PositiveVolume 2 Surface) (hΩ : ricciVolume Ω = ricciForm q hq)
    (φ : ℝ → FunR) (hf : SmoothScalarFamily (n := 2) (fun p : Surface × ℝ ↦ φ p.2 p.1) T)
    (hi : φ 0 = 0)
    (h : ∀ t ∈ Ico 0 T,
      let b := T⁻¹ • ((T-t) • q + t • (q - T • ricciForm q hq)) + ddC 2 Surface (φ t)
      IsKahler b ∧ ∀ x : Surface,
        HasDerivWithinAt (fun s ↦ φ s x) (kahlerLog b Ω x) (Ico 0 T) t) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ x : Surface, -C ≤ φ t x :=
  blowup_potential_bounds.1 q hq T hT Ω hΩ φ hf hi h

assert_no_sorry HasSemipositiveRepresentative
#print axioms HasSemipositiveRepresentative
assert_no_sorry HasSemipositiveRepresentative.bounded
#print axioms HasSemipositiveRepresentative.bounded
assert_no_sorry HasSemipositiveRepresentative.nef
#print axioms HasSemipositiveRepresentative.nef
assert_no_sorry scalar_lower_of_semipositive
#print axioms scalar_lower_of_semipositive
assert_no_sorry semipositive_of_linear_section
#print axioms semipositive_of_linear_section
assert_no_sorry potential_bounds_of_semipositive_nef
#print axioms potential_bounds_of_semipositive_nef
assert_no_sorry curve_semipositive_of_nef
#print axioms curve_semipositive_of_nef
assert_no_sorry curve_potential_bounds
#print axioms curve_potential_bounds
assert_no_sorry SphereProduct.product_semipositive_of_nef
#print axioms SphereProduct.product_semipositive_of_nef
assert_no_sorry SphereProduct.product_potential_bounds
#print axioms SphereProduct.product_potential_bounds
assert_no_sorry Ruled.blowup_semipositive_of_nef
#print axioms Ruled.blowup_semipositive_of_nef
assert_no_sorry Ruled.blowup_potential_bounds
#print axioms Ruled.blowup_potential_bounds

end KAWA
