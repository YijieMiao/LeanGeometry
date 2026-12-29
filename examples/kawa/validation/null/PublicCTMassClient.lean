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

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel m) Y (realMetric h)
variable [PreconnectedSpace Y]
assert_no_sorry image_singular_of_vanishing
assert_no_sorry analytic_ae_compl
assert_no_sorry immersed_integral
assert_no_sorry ae_immersive

example (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T)
    (ht : 0 < T) (hb : IsKahler b) (f : F) {y : Y}
    (hy : Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f y))
    (hα : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp)
    {D : Set Y} (hd : IsAnalyticSubvariety P D) (hne : D ≠ univ)
    (hz : (m.factorial : ℝ) * (∫ z in Dᶜ, relativeDet hb (holomorphicPull f α) z ∂μ(hb)) = 0) :
    range f ⊆ singularitySet w T :=
  image_singular_of_vanishing hp hw ht hb f hy hα hd hne hz

example (hb : IsKahler b) (f : F) (x : Y) (hx : Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f x))
    (A : Set Y) (ha : IsAnalyticSubvariety P A) (hne : A ≠ univ)
    (α : ↥(closedForms n X)) :
    (m.factorial : ℝ) *
      (∫ z in {z | z ∉ A ∧ Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f z)},
        relativeDet hb (holomorphicPull f α) z ∂μ(hb)) =
    topPowerIntegral hb (holomorphicPull f α) :=
  immersed_integral hb hb f hx ha hne (α := α) rfl

end KAWA.CT
