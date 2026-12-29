module

import MetricEvolution
import Mathlib.Util.AssertNoSorry

/-!
# Independent applications of the chart equation
-/

namespace KAWA.MetricEvolutionClient
open Matrix Complex Set
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "d(" i ")" => (Pi.single (i : Fin n) (1 : ℂ))

assert_no_sorry matrixLap_complexHeatMatrix_vector
#print axioms matrixLap_complexHeatMatrix_vector
assert_no_sorry metricHeatSource
#print axioms metricHeatSource
assert_no_sorry IsKahlerRicciFlow.hasDerivWithinAt_metricMatrix_mixed
#print axioms IsKahlerRicciFlow.hasDerivWithinAt_metricMatrix_mixed
assert_no_sorry IsKahlerRicciFlow.hasDerivWithinAt_metricMatrix_heat
#print axioms IsKahlerRicciFlow.hasDerivWithinAt_metricMatrix_heat

example {H : Mat} (hH : H.PosDef) {f : V → Mat} (L : EU ≃L[ℝ] V)
    {x : EU} (hf : ContDiffAt ℝ 2 f (L x)) :
    matrixLap (complexHeatMatrix L H) (fderiv ℝ (fderiv ℝ (f ∘ L)) x) =
      ∑ i, ∑ j, H⁻¹ i j • wirtingerBar (fun y ↦ wirtinger f y d(i)) (L x) d(j) :=
  matrixLap_complexHeatMatrix_vector L hH hf

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ}

example (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ico 0 T)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let g := metricMatrix (w t) e
    HasDerivWithinAt (fun s ↦ metricMatrix (w s) e z)
      ((∑ k, ∑ l, (g z)⁻¹ k l • wirtingerBar (fun y ↦ wirtinger g y d(k)) z d(l)) +
        metricHeatSource (g z) (fderiv ℝ g z)) (Ico 0 T) t :=
  hw.hasDerivWithinAt_metricMatrix_mixed ht e hz

example [DecidableEq ι] (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ico 0 T)
    (e : Chart n X) (L : EU ≃L[ℝ] V) {x : EU} (hz : L x ∈ e.val.target) :
    let g := metricMatrix (w t) e
    let G := g (L x)
    (complexHeatMatrix L G).PosDef ∧
      HasDerivWithinAt (fun s ↦ metricMatrix (w s) e (L x))
        (matrixLap (complexHeatMatrix L G) (fderiv ℝ (fderiv ℝ (g ∘ L)) x) +
          -∑ k, ∑ l, G⁻¹ k l • (wirtingerBar g (L x) d(l) *
            (G⁻¹ * wirtinger g (L x) d(k)))) (Ico 0 T) t := by
  intro g G
  exact ⟨complexHeatMatrix_posDef L (metricMatrix_posDef (hw.2.2.choose t ht) e hz),
    hw.hasDerivWithinAt_metricMatrix_heat ht e L hz⟩

end KAWA.MetricEvolutionClient
