module

import PotentialEstimates
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b χ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


example (hb : IsKahler b)
    (hgap : flowTime b < classTime n X b (firstChernClass b hb)) :
    let T := (flowTime b).toReal
    0 < T ∧ ∃ (S : ℝ) (χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) (C : ℕ → ℝ),
      T < S ∧ ENNReal.ofReal S < classTime n X b (firstChernClass b hb) ∧
      (∀ t ∈ Icc 0 S, IsKahler (b + t • χ)) ∧ ricciVolume Ω = -χ ∧
      (∀ k, 0 < C k) ∧
      (∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow b w T), ∀ t ∈ Ico 0 T,
        (∀ k, scalarCKNorm b (flowPotential hw.1 hw.2.2.choose Ω t) k ≤ C k) ∧
        ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
          (C 0)⁻¹ * b.val e z ![v,Complex.I • v] ≤ (w t).val e z ![v,Complex.I • v]) ∧
      ∀ φ : ℝ → FunR,
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T → φ 0 = 0 →
        (∀ t ∈ Ico 0 T, IsKahler (b + t • χ + ddC n X (φ t)) ∧
          ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (b + t • χ + ddC n X (φ t)) Ω x) (Ico 0 T) t) →
        ∀ t ∈ Ico 0 T, (∀ k, scalarCKNorm b (φ t) k ≤ C k) ∧
          ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
            (C 0)⁻¹ * b.val e z ![v,Complex.I • v] ≤
              (b + t • χ + ddC n X (φ t)).val e z ![v,Complex.I • v] :=
  potential_estimates_of_time_gap hb hgap

example (hb : IsKahler b) (hT : 0 < T) {S : ℝ} (hTS : T < S)
    (hB : ∀ t ∈ Icc 0 S, IsKahler (b + t • χ)) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) :
    ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
      ∀ φ : ℝ → FunR,
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T → φ 0 = 0 →
        (∀ t ∈ Ico 0 T, IsKahler (b + t • χ + ddC n X (φ t)) ∧
          ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (b + t • χ + ddC n X (φ t)) Ω x) (Ico 0 T) t) →
        ∀ t ∈ Ico 0 T, (∀ k, scalarCKNorm b (φ t) k ≤ C k) ∧
          ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
            (C 0)⁻¹ * b.val e z ![v,Complex.I • v] ≤
              (b + t • χ + ddC n X (φ t)).val e z ![v,Complex.I • v] := by
  obtain ⟨C,hC,_,h⟩ := subcritical_estimates hb hT hTS hB Ω hχ
  exact ⟨C,hC,h⟩

assert_no_sorry KAWA.flowPotential_spatial_integral
#print axioms KAWA.flowPotential_spatial_integral
assert_no_sorry KAWA.flowPotential_spatial_bound
#print axioms KAWA.flowPotential_spatial_bound
assert_no_sorry KAWA.subcritical_potential_chart
#print axioms KAWA.subcritical_potential_chart
assert_no_sorry KAWA.subcritical_potential_norm
#print axioms KAWA.subcritical_potential_norm
assert_no_sorry KAWA.subcritical_estimates
#print axioms KAWA.subcritical_estimates
assert_no_sorry KAWA.potential_estimates_of_time_gap
#print axioms KAWA.potential_estimates_of_time_gap

end KAWA
