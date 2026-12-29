module

import OpenInitial
import Mathlib.Util.AssertNoSorry

/-!
# Initial estimates in an open chart

These clients test the forcing induced by a prescribed trace, the
inhomogeneous initial value estimate and the actual metric system.
The last use evaluates the unweighted Hessian at a prescribed time
including the initial face.
-/

namespace KAWA.OpenDomain.InitialClient
open Matrix Complex Set KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean

set_option maxHeartbeats 1300000

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α R₀ : ℝ≥0}
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "M" => Matrix ι ι ℝ

assert_no_sorry initial_control
#print axioms initial_control
assert_no_sorry exists_initial_radius
#print axioms exists_initial_radius
assert_no_sorry spatialSecond
#print axioms spatialSecond
assert_no_sorry initial_hessian_of_comparison
#print axioms initial_hessian_of_comparison

example (u : ℝ → E → F) (p : ParabolicPoint E) :
    spatialSecond u p = fderiv ℝ (fderiv ℝ (u p.time)) p.space := rfl

example (K : Set M) (hc : IsCompact K) (D : ℝ≥0) (ha : α ≤ 1)
    (o : EU) (r : ℝ) (g : EU → F) (hg : ∀ x ∈ Metric.closedBall o r, ContDiffAt ℝ 3 g x) :
    ∃ B : ℝ≥0, ∀ (S : Set (ParabolicPoint EU)), (∀ p ∈ S, p.space ∈ Metric.closedBall o r) →
      ∀ (A : ParabolicPoint EU → M), MapsTo A S K →
      (∀ i j, LipschitzOnWith D (fun p ↦ A p i j) S) →
      Controlled α B S (lower (fun _ ↦ g)) ∧
      Controlled α B S (fun p ↦ fderiv ℝ (fderiv ℝ g) p.space) ∧
      Controlled α B S (fun p ↦ matrixLap (A p) (fderiv ℝ (fderiv ℝ g) p.space)) :=
  initial_control K hc D ha o r g hg

variable [DecidableEq ι] [Nonempty ι]

example (K : Set M) (hc : IsCompact K) (hK : ∀ A ∈ K, A.PosDef)
    (D : ℝ≥0) (ha : 0 < α) (hl : α < 1) (hR₀ : 0 < R₀)
    (o : EU) (r : ℝ) (g : EU → F) (hg : ∀ x ∈ Metric.closedBall o r, ContDiffAt ℝ 3 g x) :
    ∃ R : ℝ≥0, 0 < R ∧ R < R₀ ∧ ∃ H : ℝ≥0, ∀ (x : EU) (T : ℝ≥0),
      Metric.closedBall x (R : ℝ) ⊆ Metric.closedBall o r → 0 < T → T ≤ R^2 →
      ∀ A : ℝ → EU → M,
      (∀ p ∈ cylinder x R T, A p.time p.space ∈ K) →
      (∀ i j, LipschitzOnWith D (fun p : ParabolicPoint EU ↦ A p.time p.space i j)
        (cylinder x R T)) →
      ∀ C : ℝ≥0, ∀ u f : ℝ → EU → F, (∀ y ∈ Metric.closedBall x (R : ℝ), u 0 y = g y) →
      Controlled α C (cylinder x R T) (lower u) →
      Controlled α C (cylinder x R T) (fun p ↦ f p.time p.space) →
      (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (u p.time) p.space ∧
        HasDerivWithinAt (fun t ↦ u t p.space)
          (matrixLap (A p.time p.space) (fderiv ℝ (fderiv ℝ (u p.time)) p.space) +
            f p.time p.space) (Icc 0 T) p.time) →
      Controlled α (H * (1 + C)) (cylinder x (R / 2) T)
        (fun p ↦ fderiv ℝ (fderiv ℝ (u p.time)) p.space) :=
  exists_initial_radius K hc hK D ha hl hR₀ o r g hg

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
  {b : ↥(closedForms n X)}

example (hb : IsKahler b) {U : Set X} (hu : IsOpen U)
    (e : Chart n X) (L : EU ≃L[ℝ] V) (o : EU) {r R' : ℝ} (hr : r < R')
    (hs : MapsTo L (Metric.closedBall o R') e.val.target)
    (hin : ∀ y ∈ Metric.closedBall o R', e.val.symm (L y) ∈ U)
    {N : ℝ} (hN : 0 < N) (ha : 0 < α) (hl : α < 1) (hR₀ : 0 < R₀) :
    ∀ a : ↥(closedForms n X), IsKahler a →
      ∃ R : ℝ≥0, 0 < R ∧ R < R₀ ∧ ∃ H : ℝ≥0,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn a w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ (x : EU) (T : ℝ≥0), Metric.closedBall x (R : ℝ) ⊆ Metric.closedBall o r →
      0 < T → T ≤ R^2 → ENNReal.ofReal T < τ →
      let g := fun t ↦ metricMatrix (w t) e
      let G := fun t ↦ g t ∘ L
      let Q := fun t y ↦ metricHeatSource (G t y) (fderiv ℝ (g t) (L y))
      ∀ C : ℝ≥0, Controlled α C (cylinder x R T) (lower G) →
        Controlled α C (cylinder x R T) (fun p ↦ Q p.time p.space) →
        Controlled α (H * (1+C)) (cylinder x (R / 2) T) (spatialSecond G) :=
  initial_hessian_of_comparison hb hu e L o hr hs hin hN ha hl hR₀

private theorem test_hessian {u : ℝ → E → F} {Q : Set (ParabolicPoint E)}
    {B : ℝ≥0} (h : Controlled α B Q (spatialSecond u))
    {t : ℝ} {x : E} (hp : parabolicPoint t x ∈ Q) (v w : E) :
    ‖fderiv ℝ (fderiv ℝ (u t)) x v w‖ ≤ B * ‖v‖ * ‖w‖ := by
  let D := spatialSecond u (parabolicPoint t x)
  exact ((D v).le_opNorm w).trans (mul_le_mul_of_nonneg_right
    ((D.le_opNorm v).trans (mul_le_mul_of_nonneg_right (h.1 _ hp) (norm_nonneg _))) (norm_nonneg _))

example (hb : IsKahler b) {U : Set X} (hu : IsOpen U)
    (e : Chart n X) (L : EU ≃L[ℝ] V) (o : EU) {r R' : ℝ} (hr : r < R')
    (hs : MapsTo L (Metric.closedBall o R') e.val.target)
    (hin : ∀ y ∈ Metric.closedBall o R', e.val.symm (L y) ∈ U)
    {N : ℝ} (hN : 0 < N) (ha : 0 < α) (hl : α < 1) (hR₀ : 0 < R₀) :
    ∀ a : ↥(closedForms n X), IsKahler a →
      ∃ R : ℝ≥0, 0 < R ∧ R < R₀ ∧ ∃ H : ℝ≥0,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn a w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ (x : EU) (T : ℝ≥0), Metric.closedBall x (R : ℝ) ⊆ Metric.closedBall o r →
      0 < T → T ≤ R^2 → ENNReal.ofReal T < τ →
      let g := fun t ↦ metricMatrix (w t) e
      let G := fun t ↦ g t ∘ L
      let Q := fun t y ↦ metricHeatSource (G t y) (fderiv ℝ (g t) (L y))
      ∀ C : ℝ≥0, Controlled α C (cylinder x R T) (lower G) →
        Controlled α C (cylinder x R T) (fun p ↦ Q p.time p.space) →
        ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ v z : EU,
          ‖fderiv ℝ (fderiv ℝ (G t)) x v z‖ ≤ H * (1 + (C : ℝ)) * ‖v‖ * ‖z‖ := by
  intro a ha'
  obtain ⟨R,hR,hRR,H,hH⟩ := initial_hessian_of_comparison hb hu e L o hr hs hin hN ha hl hR₀ a ha'
  refine ⟨R,hR,hRR,H,?_⟩
  intro τ w hw hc x T hx ht ht' hτ g G Q C hu hf t h v z
  have hbnd := hH τ w hw hc x T hx ht ht' hτ C hu hf
  have hp : parabolicPoint t x ∈ cylinder x (R / 2) T :=
    ⟨h,Metric.mem_closedBall_self (R / 2 : ℝ≥0).coe_nonneg⟩
  exact test_hessian hbnd hp v z

end KAWA.OpenDomain.InitialClient
