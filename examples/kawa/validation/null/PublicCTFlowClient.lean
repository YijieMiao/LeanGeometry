module

import KAWANull

import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.CT
open Filter Set MeasureTheory Function TopologicalSpace
open scoped Manifold ContDiff Topology MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {m n : ℕ} {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) Y] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ,Fin m → ℂ) ω Y] [IsManifold 𝓘(ℂ,Fin n → ℂ) ω X]
  [T2Space Y] [CompactSpace Y] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)} {b : ↥(closedForms m Y)}
  {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "P" => (Fin m → ℂ)
local notation "Q" => (Fin n → ℂ)
local notation "F" => C^ω⟮𝓘(ℂ,P), Y; 𝓘(ℂ,Q), X⟯
variable {u : X → WithBot ℝ} {c : ℝ}

assert_no_sorry flow_from_model
assert_no_sorry endpoint_positive_of_finite
assert_no_sorry flow_from_covered_model

example (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T)
    (ht : 0 < T) (hα : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp)
    (hm : ∀ x, LogModelAt n u x) (hc : 0 < c) (hl : ∀ x, UpperLeviAt p α c u x) :
    IsAnalyticSubvariety Q {x | u x = ⊥} ∧ singularitySet w T ⊆ {x | u x = ⊥} ∧
    ∀ (U : Opens X) [Nonempty U], (∀ x ∈ U, u x ≠ ⊥) →
      ∃ g : ↥(closedForms n U), OpenDomain.IsKahler g ∧ SmoothTerminalOn U w T g :=
  flow_from_model hp hw ht hα hm hc hl

example [PreconnectedSpace Y]
    (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T) (ht : 0 < T)
    (hα : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp)
    (hm : ∀ x, LogModelAt n u x) (hc : 0 < c) (hl : ∀ x, UpperLeviAt p α c u x)
    (hb : IsKahler b) (f : F) {y z : Y}
    (hy : Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f y)) (hz : u (f z) ≠ ⊥) :
    0 < topPowerIntegral hb (holomorphicPull f α) :=
  endpoint_positive_of_finite hp hw ht hα hm hc hl hb f hy hz

example [PreconnectedSpace X]
    (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T)
    (ht : 0 < T) (hα : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp)
    (hm : ∀ x, LogModelAt n u x) (hc : 0 < c) (hl : ∀ x, UpperLeviAt p α c u x)
    {x₀ : X} (hx : u x₀ ≠ ⊥)
    {ι : Type*} {k : ι → ℕ} {M : ι → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Fin (k i) → ℂ) (M i)]
    [∀ i, IsManifold 𝓘(ℂ,Fin (k i) → ℂ) ω (M i)] [∀ i, T2Space (M i)]
    [∀ i, CompactSpace (M i)] [∀ i, PreconnectedSpace (M i)]
    {q : ∀ i, ↥(closedForms (k i) (M i))} (hq : ∀ i, IsKahler (q i))
    (f : ∀ i, C^ω⟮𝓘(ℂ,Fin (k i) → ℂ), M i; 𝓘(ℂ,Q), X⟯)
    (hi : ∀ i, ∃ y : M i, Injective (mfderiv 𝓘(ℂ,Fin (k i) → ℂ) 𝓘(ℂ,Q) (f i) y))
    (hz : ∀ i, topPowerIntegral (hq i) (holomorphicPull (f i) α) = 0)
    (hcover : ∀ x, u x = ⊥ → ∃ i, x ∈ range (f i)) :
    singularitySet w T = {x | u x = ⊥} ∧
    singularitySet w T = ⋃ i, range (f i) ∧
    IsAnalyticSubvariety Q (singularitySet w T) ∧
    (∀ Ω : PositiveVolume n X, Integrable (fun x ↦ (u x).unbotD 0) (positiveVolumeMeasure hp Ω) ∧
      ∀ᵐ x ∂positiveVolumeMeasure hp Ω, u x ≠ ⊥) ∧
    ∃ U : Opens X, (U : Set X) = (singularitySet w T)ᶜ ∧ x₀ ∈ U ∧
      ∃ (_hU : Nonempty U) (g : ↥(closedForms n U)), OpenDomain.IsKahler g ∧ SmoothTerminalOn U w T g :=
  flow_from_covered_model hp hw ht hα hm hc hl hx hq f hi hz hcover

end KAWA.CT
