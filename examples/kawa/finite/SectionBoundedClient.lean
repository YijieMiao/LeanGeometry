module

import SectionBoundedEquivalence
import Mathlib.Util.AssertNoSorry

/-! # Independent applications of the finite scalar correspondence and Proposition 4.14 -/

noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example (h₀ : IsKahler w₀) (hT : 0 < T) (Ω : PositiveVolume n X)
    (hΩ : ricciVolume Ω = ricciForm w₀ h₀) :
    let α := w₀ - T • ricciForm w₀ h₀
    let b := fun s : ℝ ↦ T⁻¹ • ((T - s) • w₀ + s • α)
    IsKahlerRicciFlow w₀ w T ↔
      ∃ φ : ℝ → FunR, SmoothScalarFamily (n := n) (fun y : X × ℝ ↦ φ y.2 y.1) T ∧
        φ 0 = 0 ∧ ∀ t ∈ Ico 0 T,
          w t = b t + ddC n X (φ t) ∧ IsKahler (b t + ddC n X (φ t)) ∧
          ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (b t + ddC n X (φ t)) Ω x) (Ico 0 T) t :=
  finite_flow_iff_interpolated_scalar h₀ hT Ω hΩ

example :
    (∀ (a : ↥(closedForms n X)) (ha : IsKahler a) (τ : ℝ), 0 < τ →
      ∀ (Ω : PositiveVolume n X), ricciVolume Ω = ricciForm a ha →
      ∀ φ : ℝ → FunR, SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) τ →
      φ 0 = 0 →
      (∀ t ∈ Ico 0 τ,
        let g := τ⁻¹ • ((τ - t) • a + t • (a - τ • ricciForm a ha)) + ddC n X (φ t)
        IsKahler g ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
          (kahlerLog g Ω x) (Ico 0 τ) t) →
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 τ, ∀ x : X, -C ≤ φ t x) ↔
    (∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (α : ↥(closedForms n X)),
      IsNef n X (classOf n X α) →
      (∃ r : ℝ, 0 < r ∧ classOf n X α + r • firstChernClass b hb ∈ kahlerCone n X) →
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ η : FunR,
        (∀ (f : Chart n X) z, z ∈ f.val.target → ∀ v : V,
          -ε * b.val f z ![v, Complex.I • v] ≤
            (α + ddC n X η).val f z ![v, Complex.I • v]) ∧
        (⨆ x : X, |η x|) ≤ C₀) :=
  proposition_4_14 (n := n) (X := X)

example (h : ∀ (p : ↥(closedForms n X)) (hp : IsKahler p) (S : ℝ), 0 < S →
      flowTime p = ENNReal.ofReal S → ScalarPotentialLower p hp S)
    (h₀ : IsKahler w₀) (α : ↥(closedForms n X)) (hn : IsNef n X (classOf n X α))
    (r : ℝ) (hr : 0 < r)
    (hs : classOf n X α + r • firstChernClass w₀ h₀ ∈ kahlerCone n X) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ η : FunR,
      (∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
        -ε * w₀.val e z ![v, Complex.I • v] ≤
          (α + ddC n X η).val e z ![v, Complex.I • v]) ∧
      (⨆ x : X, |η x|) ≤ C :=
  (proposition_4_14_maximal (n := n) (X := X)).mp h w₀ h₀ α hn ⟨r,hr,hs⟩

example (h : ∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (α : ↥(closedForms n X)),
      IsNef n X (classOf n X α) →
      (∃ r : ℝ, 0 < r ∧ classOf n X α + r • firstChernClass b hb ∈ kahlerCone n X) →
      HasBoundedPotential b α)
    (h₀ : IsKahler w₀) (hT : 0 < T)
    (Ω : PositiveVolume n X) (hΩ : ricciVolume Ω = ricciForm w₀ h₀)
    (φ : ℝ → FunR) (hf : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T)
    (hi : φ 0 = 0)
    (he : ∀ t ∈ Ico 0 T,
      let g := T⁻¹ • ((T - t) • w₀ + t • (w₀ - T • ricciForm w₀ h₀)) + ddC n X (φ t)
      IsKahler g ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
        (kahlerLog g Ω x) (Ico 0 T) t) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ x : X, -C ≤ φ t x :=
  (proposition_4_14 (n := n) (X := X)).mpr h w₀ h₀ T hT Ω hΩ φ hf hi he

end KAWA

assert_no_sorry KAWA.finite_flow_iff_affine_scalar
#print axioms KAWA.finite_flow_iff_affine_scalar
assert_no_sorry KAWA.finite_flow_iff_interpolated_scalar
#print axioms KAWA.finite_flow_iff_interpolated_scalar
assert_no_sorry KAWA.ScalarPotentialLower
#print axioms KAWA.ScalarPotentialLower
assert_no_sorry KAWA.HasBoundedPotential
#print axioms KAWA.HasBoundedPotential
assert_no_sorry KAWA.hasBoundedPotential_iff
#print axioms KAWA.hasBoundedPotential_iff
assert_no_sorry KAWA.hasBoundedPotential_congr
#print axioms KAWA.hasBoundedPotential_congr
assert_no_sorry KAWA.scalarPotentialLower_iff_endpoint
#print axioms KAWA.scalarPotentialLower_iff_endpoint
assert_no_sorry KAWA.bounded_potential_of_maximal_estimate
#print axioms KAWA.bounded_potential_of_maximal_estimate
assert_no_sorry KAWA.scalar_estimate_of_bounded_potentials
#print axioms KAWA.scalar_estimate_of_bounded_potentials
assert_no_sorry KAWA.proposition_4_14
#print axioms KAWA.proposition_4_14
assert_no_sorry KAWA.proposition_4_14_maximal
#print axioms KAWA.proposition_4_14_maximal
assert_no_sorry KAWA.proposition_4_14_universal
#print axioms KAWA.proposition_4_14_universal
