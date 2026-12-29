module

import KAWARegular
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.CT.Reviewer

open Set MeasureTheory DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.Measure
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {m n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [ChartedSpace (Fin m → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y]
    [CompactSpace X] [CompactSpace Y] [PreconnectedSpace Y] [T2Space Y]
    {b : ↥(closedForms m Y)} {α p : ↥(closedForms n X)}
    {f : C^ω⟮𝓘(ℂ, Fin m → ℂ), Y; 𝓘(ℂ, Fin n → ℂ), X⟯}
    {V : Set X} {D : Set Y} {r : X → Y}

example (hb : IsKahler b) (h : OverRegular V f D r) :
    regularIntegral m V α = topPowerIntegral hb (holomorphicPull f α) :=
  integral_on_resolution hb α h

local notation "E" => EuclideanSpace ℂ (Fin m)
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "ν" => modelHaar («E» := E)

example (hb : IsKahler b) (h : OverRegular V f D r) {I : Type*} [Countable I]
    (P : I → RegularPatch (n := n) m V) (B : I → Set E) (cover : PartitionsRegular P B) :
    (∀ i, IntegrableOn (paramTop α (P i).g) (B i) ν) ∧
    Summable (fun i ↦ ∫ z in B i, ‖paramTop α (P i).g z‖ ∂ν) ∧
    HasSum (fun i ↦ (m.factorial : ℝ) * ∫ z in B i, paramTop α (P i).g z ∂ν)
      (regularIntegral m V α) :=
  integral_every_partition hb α h cover

variable [T2Space X] {T : ℝ} {w : ℝ → ↥(closedForms n X)}

example (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T) (t : 0 < T)
    (hb : IsKahler b) (h : OverRegular V f D r)
    (endpoint : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp)
    (zero : regularIntegral m V α = 0) :
    V ⊆ singularitySet w T :=
  singular_of_regular_zero hp hw t hb h endpoint zero

example (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T) (t : 0 < T)
    (endpoint : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp)
    (res : HasModifications n X) {q : X → WithBot ℝ} {δ : ℝ}
    (logs : ∀ x, LogModelAt n q x) (pos : 0 < δ) (levi : ∀ x, UpperLeviAt p α δ q x)
    (poles : {x | q x = ⊥} ⊆ integralNull α) {x₀ : X} (finite : q x₀ ≠ ⊥) :
    singularitySet w T = integralNull α ∧ integralNull α = {x | q x = ⊥} ∧
    IsAnalyticSubvariety (Fin n → ℂ) (singularitySet w T) ∧
    ∃ U : Opens X, (U : Set X) = (integralNull α)ᶜ ∧ x₀ ∈ U ∧
      ∃ (_ : Nonempty U) (g : ↥(closedForms n U)), OpenDomain.IsKahler g ∧
        SmoothTerminalOn U w T g :=
  flow_on_regular_complement hp hw t endpoint res logs pos levi poles finite

assert_no_sorry integral_on_resolution
assert_no_sorry integral_every_partition
assert_no_sorry singular_of_regular_zero
assert_no_sorry flow_on_regular_complement
end KAWA.CT.Reviewer
