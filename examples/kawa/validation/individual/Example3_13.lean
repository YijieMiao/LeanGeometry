import KAWASection35
import Mathlib.Util.AssertNoSorry

/-! # Public applications from the three topological hypotheses -/

noncomputable section
namespace KAWA.Uni
open Set Filter Topology TopologicalSpace RiemannDynamics KAWA.Disc
open scoped Manifold ContDiff Pointwise
local notation "V" => (Fin 1 → ℂ)
local notation "J" => 𝓘(ℂ,V)
local notation "C" => 𝓘(ℂ)
set_option maxHeartbeats 2600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open scoped ENNReal
local notation "P" => OnePoint ℂ
open KAWA.Sphere

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold J ω X]
  [CompactSpace X] [T2Space X]

example (e : X ≃ₜ Circle × Circle) :
    ∃ Λ : AddSubgroup ℂ, ∃ _ : DiscreteTopology Λ, ∃ _ : CompactSpace (ℂ ⧸ Λ),
      IsZLattice ℝ Λ.toIntSubmodule ∧ Module.finrank ℤ Λ.toIntSubmodule = 2 ∧
      ∃ g : Diffeomorph J J X (ℂ ⧸ Λ) ω, ∀ r : ℝ, 0 < r →
    ∃ (b : ↥(closedForms 1 (ℂ ⧸ Λ))) (hb : IsKahler b),
      (∀ (f : Chart 1 (ℂ ⧸ Λ)) z, z ∈ f.val.target → metricMatrix b f z 0 0 = (r : ℂ)) ∧
      ricciForm b hb = 0 ∧
      (∀ (e : Chart 1 X) (f : Chart 1 (ℂ ⧸ Λ)) z, z ∈ e.val.target →
        g (e.val.symm z) ∈ f.val.source → ∀ u v : V,
        (biholoPull g b).val e z ![u,v] = b.val f (f.val (g (e.val.symm z)))
          ![fderiv ℂ (f.val ∘ g ∘ e.val.symm) z u,fderiv ℂ (f.val ∘ g ∘ e.val.symm) z v]) ∧
      ricciForm (biholoPull g b) (biholoPull_kahler g hb) = 0 ∧
      kahlerMetricVolume (biholoPull_kahler g hb) = kahlerMetricVolume hb ∧
      ∀ (a : ↥(closedForms 1 X)) (ha : IsKahler a),
        firstChernClass a ha = 0 ∧ flowTime a = ⊤ ∧
        ∃ w, IsForwardMaximal a w ⊤ ∧ ∀ t : ℝ, 0 ≤ t →
          classOf 1 X (w t) = classOf 1 X a ∧ flowVol ha w t = kahlerMetricVolume ha :=
  example_3_13 e

assert_no_sorry KAWA.Uni.example_3_13
#print axioms KAWA.Uni.example_3_13

end KAWA.Uni
