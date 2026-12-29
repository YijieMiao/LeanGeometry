module

import OpenFields
import Mathlib.Util.AssertNoSorry

/-!
# Clients of the local regularity statements
-/

namespace KAWA.OpenDomain.FieldClient
open Set Filter KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder

set_option maxHeartbeats 1300000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {T R : ℝ≥0} {U : Set E} {g : ℝ → E → F}
local notation "J" => Icc (0 : ℝ) (T : ℝ)

assert_no_sorry LocallySmoothOnProduct.sub_initial
#print axioms LocallySmoothOnProduct.sub_initial
assert_no_sorry LocallySmoothOnProduct.sq_cutoff
#print axioms LocallySmoothOnProduct.sq_cutoff
assert_no_sorry LocallySmoothOnProduct.closed_fields
#print axioms LocallySmoothOnProduct.closed_fields
assert_no_sorry IsKahlerRicciFlowOn.shifted_metric_smooth
#print axioms IsKahlerRicciFlowOn.shifted_metric_smooth
assert_no_sorry IsKahlerRicciFlowOn.shifted_metric_fields
#print axioms IsKahlerRicciFlowOn.shifted_metric_fields
assert_no_sorry IsKahlerRicciFlowOn.squared_metric_fields
#print axioms IsKahlerRicciFlowOn.squared_metric_fields
assert_no_sorry IsKahlerRicciFlowOn.squared_metric_profile
#print axioms IsKahlerRicciFlowOn.squared_metric_profile

example (h : LocallySmoothOnProduct J U g) (hu : IsOpen U) :
    LocallySmoothOnProduct J U (fun t y ↦ g t y - g 0 y) :=
  h.sub_initial hu

example (h : LocallySmoothOnProduct J U g) {χ : ℝ → E → ℝ}
    (hc : ContDiff ℝ ∞ (fun p : ℝ × E ↦ χ p.1 p.2)) :
    LocallySmoothOnProduct J U (fun t y ↦ χ t y ^ 2 • g t y) :=
  h.sq_cutoff hc

example (h : LocallySmoothOnProduct J U g)
    (hu : IsOpen U) (hT : 0 < T) (x : E) (hx : Metric.closedBall x (R : ℝ) ⊆ U) :
    let S := J ×ˢ Metric.closedBall x (R : ℝ)
    ContinuousOn (fun p : ParabolicPoint E ↦ g p.time p.space) (cylinder x R T) ∧
    ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) S ∧
    ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (g p.1) p.2) S ∧
    ContinuousOn (fun p : ℝ × E ↦ (fderiv ℝ (fderiv ℝ (g p.1)) p.2,
      derivWithin (fun t ↦ g t p.2) J p.1)) S ∧
    (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (g p.time) p.space) ∧
    ∀ j k : ℕ, ContinuousOn (fun p : ℝ × E ↦
      iteratedFDeriv ℝ k (fun y ↦ iteratedDerivWithin j (fun t ↦ g t y) J p.1) p.2) S :=
  h.closed_fields hu hT x hx

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}
  {τ : ℝ≥0∞} {s : ℝ}
local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)

example (hw : OpenDomain.IsKahlerRicciFlowOn w₀ w τ) (e : Chart n X) (L : EU ≃L[ℝ] V)
    (hs : 0 ≤ s) (hτ : ENNReal.ofReal (s + T) < τ) :
    LocallySmoothOnProduct J (L ⁻¹' e.val.target)
      (fun t y ↦ metricMatrix (w (s+t)) e (L y)) :=
  hw.shifted_metric_smooth e L hs hτ

example (hw : OpenDomain.IsKahlerRicciFlowOn w₀ w τ) (e : Chart n X) (L : EU ≃L[ℝ] V)
    (hs : 0 ≤ s) (hτ : ENNReal.ofReal (s + T) < τ) (hT : 0 < T)
    (x : EU) (hx : MapsTo L (Metric.closedBall x (R : ℝ)) e.val.target) :
    let g := fun t y ↦ metricMatrix (w (s+t)) e (L y)
    let S := J ×ˢ Metric.closedBall x (R : ℝ)
    ContinuousOn (fun p : ParabolicPoint EU ↦ g p.time p.space) (cylinder x R T) ∧
    ContinuousOn (fun p : ℝ × EU ↦ g p.1 p.2) S ∧
    ContinuousOn (fun p : ℝ × EU ↦ fderiv ℝ (g p.1) p.2) S ∧
    ContinuousOn (fun p : ℝ × EU ↦ (fderiv ℝ (fderiv ℝ (g p.1)) p.2,
      derivWithin (fun t ↦ g t p.2) J p.1)) S ∧
    (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (g p.time) p.space) ∧
    ∀ j k : ℕ, ContinuousOn (fun p : ℝ × EU ↦
      iteratedFDeriv ℝ k (fun y ↦ iteratedDerivWithin j (fun t ↦ g t y) J p.1) p.2) S :=
  hw.shifted_metric_fields e L hs hτ hT x hx

example (hw : OpenDomain.IsKahlerRicciFlowOn w₀ w τ) (e : Chart n X) (L : EU ≃L[ℝ] V)
    (hs : 0 ≤ s) (hτ : ENNReal.ofReal (s + T) < τ) (hT : 0 < T)
    (x : EU) (hx : MapsTo L (Metric.closedBall x (R : ℝ)) e.val.target)
    (χ : ℝ → EU → ℝ) (hχ : ContDiff ℝ ∞ (fun p : ℝ × EU ↦ χ p.1 p.2)) :
    let g := fun t y ↦ metricMatrix (w (s+t)) e (L y)
    let regular := fun u : ℝ → EU → Matrix (Fin n) (Fin n) ℂ ↦
      let v := fun t y ↦ χ t y ^ 2 • u t y
      let S := J ×ˢ Metric.closedBall x (R : ℝ)
      ContinuousOn (fun p : ParabolicPoint EU ↦ v p.time p.space) (cylinder x R T) ∧
      ContinuousOn (fun p : ℝ × EU ↦ (fderiv ℝ (fderiv ℝ (v p.1)) p.2,
        derivWithin (fun t ↦ v t p.2) J p.1)) S ∧
      ContinuousOn (fun p : ℝ × EU ↦ fderiv ℝ (v p.1) p.2) S ∧
      (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (u p.time) p.space) ∧
      (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (χ p.time) p.space ∧
        HasDerivWithinAt (fun t ↦ χ t p.space)
          (derivWithin (fun t ↦ χ t p.space) J p.time) J p.time)
    regular g ∧ regular (fun t y ↦ g t y - g 0 y) :=
  hw.squared_metric_fields e L hs hτ hT x hx χ hχ

example (hw : OpenDomain.IsKahlerRicciFlowOn w₀ w τ) (e : Chart n X) (L : EU ≃L[ℝ] V)
    (hs : 0 ≤ s) (hτ : ENNReal.ofReal (s + T) < τ) (hT : 0 < T)
    (x : EU) (hx : MapsTo L (Metric.closedBall x (R : ℝ)) e.val.target)
    (χ : ℝ → EU → ℝ) (hχ : ContDiff ℝ 2 (fun p : ℝ × EU ↦ χ p.1 p.2))
    (b : EU → Matrix (Fin n) (Fin n) ℂ)
    (hb : ∀ y ∈ Metric.closedBall x (R : ℝ), ContDiffAt ℝ 2 b y) :
    let u := fun t y ↦ metricMatrix (w (s+t)) e (L y) - b y
    let v := fun t y ↦ χ t y ^ 2 • u t y
    let S := J ×ˢ Metric.closedBall x (R : ℝ)
    ContinuousOn (fun p : ParabolicPoint EU ↦ v p.time p.space) (cylinder x R T) ∧
    ContinuousOn (fun p : ℝ × EU ↦ (fderiv ℝ (fderiv ℝ (v p.1)) p.2,
      derivWithin (fun t ↦ v t p.2) J p.1)) S ∧
    ContinuousOn (fun p : ℝ × EU ↦ fderiv ℝ (v p.1) p.2) S ∧
    (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (u p.time) p.space) ∧
    (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (χ p.time) p.space ∧
      HasDerivWithinAt (fun t ↦ χ t p.space)
        (derivWithin (fun t ↦ χ t p.space) J p.time) J p.time) :=
  hw.squared_metric_profile e L hs hτ hT x hx χ hχ b hb

example (hw : IsKahlerRicciFlowOn w₀ w τ) (e : Chart n X) (L : EU ≃L[ℝ] V)
    (hs : 0 ≤ s) (hτ : ENNReal.ofReal (s + T) < τ) (hT : 0 < T)
    (x : EU) (hx : MapsTo L (Metric.closedBall x (R : ℝ)) e.val.target)
    (ψ : EU → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    let G := fun t y ↦ metricMatrix (w (s+t)) e (L y)
    let v := fun t y ↦ ψ y ^ 2 • (G t y - G 0 y)
    ContinuousOn (fun p : ParabolicPoint EU ↦ v p.time p.space) (cylinder x R T) ∧
      ContinuousOn (fun p : ℝ × EU ↦ (fderiv ℝ (fderiv ℝ (v p.1)) p.2,
        derivWithin (fun t ↦ v t p.2) J p.1)) (J ×ˢ Metric.closedBall x (R : ℝ)) := by
  intro G v
  have h := (hw.squared_metric_fields e L hs hτ hT x hx (fun _ ↦ ψ)
    (hψ.comp contDiff_snd)).2
  exact ⟨h.1,h.2.1⟩

end KAWA.OpenDomain.FieldClient
