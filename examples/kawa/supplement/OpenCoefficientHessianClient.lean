module

import OpenCoefficientHessian
import Mathlib.Util.AssertNoSorry

/-!
# Clients of the translated, weighted Hessian estimate

In the last application the heat operator, the compact family and the
parabolic matrix modulus are all inferred from the geometric hypotheses.
The endpoint Hessian is evaluated on two arbitrary real directions.
-/

namespace KAWA.OpenDomain.WeightedClient
open Matrix Complex Set KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean

set_option maxHeartbeats 1400000

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => Matrix ι ι ℝ

assert_no_sorry elapsedHessian
#print axioms elapsedHessian
assert_no_sorry IsKahlerRicciFlowOn.weighted_metric_equation
#print axioms IsKahlerRicciFlowOn.weighted_metric_equation
assert_no_sorry exists_weighted_radius
#print axioms exists_weighted_radius
assert_no_sorry weighted_hessian_of_comparison
#print axioms weighted_hessian_of_comparison
assert_no_sorry hessian_apply_le
#print axioms hessian_apply_le

example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → E → F) (p : ParabolicPoint E) :
    elapsedHessian g p = p.time • fderiv ℝ (fderiv ℝ (g p.time)) p.space := rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
  {b w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {τ : ℝ≥0∞}

example (hw : IsKahlerRicciFlowOn w₀ w τ)
    (e : Chart n X) (L : EU ≃L[ℝ] V) {x : EU} (hx : L x ∈ e.val.target)
    {s T t : ℝ} (hs : 0 ≤ s) (hT : ENNReal.ofReal (s + T) < τ) (ht : t ∈ Icc 0 T) :
    let g := fun z ↦ metricMatrix (w (s + z)) e
    let G := fun z ↦ g z ∘ L
    let u := fun z y ↦ z • G z y
    let f := t • metricHeatSource (G t x) (fderiv ℝ (g t) (L x)) + G t x
    HasDerivWithinAt (fun z ↦ u z x)
      (matrixLap (complexHeatMatrix L (G t x)) (fderiv ℝ (fderiv ℝ (u t)) x) + f)
      (Icc 0 T) t :=
  hw.weighted_metric_equation e L hx hs hT ht

variable {α R₀ : ℝ≥0} {r : ℝ}

example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → E → F}
    {Q : Set (ParabolicPoint E)} {C : ℝ≥0} (h : Controlled α C Q (elapsedHessian G))
    {t : ℝ} {x : E} (hp : parabolicPoint t x ∈ Q) (ht : 0 < t) (v u : E) :
    ‖fderiv ℝ (fderiv ℝ (G t)) x v u‖ ≤ (C : ℝ) / t * ‖v‖ * ‖u‖ :=
  hessian_apply_le h hp ht v u

variable [DecidableEq ι] [Nonempty ι]

example (K : Set M) (hc : IsCompact K)
    (hK : ∀ A ∈ K, A.PosDef) (ha : 0 < α) (hl : α < 1) (D : ℝ≥0)
    (hR₀ : 0 < R₀) :
    ∃ R : ℝ≥0, 0 < R ∧ R < R₀ ∧ ∃ H : ℝ≥0,
      ∀ (e : Chart n X) (L : EU ≃L[ℝ] V) (o : EU) (r : ℝ),
      MapsTo L (Metric.closedBall o r) e.val.target →
      ∀ (a : ↥(closedForms n X)) (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)),
      IsKahlerRicciFlowOn a w τ →
      let A := fun p : ParabolicPoint EU ↦ complexHeatMatrix L (metricMatrix (w p.time) e (L p.space))
      ∀ ε : ℝ, 0 ≤ ε →
      MapsTo A (parabolicCylinder {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ}
        (Metric.closedBall o r)) K →
      LipschitzOnWith D A (parabolicCylinder {t : ℝ | ε ≤ t ∧ ENNReal.ofReal t < τ}
        (Metric.closedBall o r)) →
      ∀ (x : EU) (s : ℝ) (T : ℝ≥0), Metric.closedBall x (R : ℝ) ⊆ Metric.closedBall o r →
      ε ≤ s → 0 < T → T ≤ R^2 → ENNReal.ofReal (s + T) < τ →
      let g := fun t ↦ metricMatrix (w (s + t)) e
      let G := fun t ↦ g t ∘ L
      let u := fun t y ↦ t • G t y
      let f := fun t y ↦ t • metricHeatSource (G t y) (fderiv ℝ (g t) (L y)) + G t y
      ∀ C : ℝ≥0, Controlled α C (cylinder x R T) (lower u) →
        Controlled α C (cylinder x R T) (fun p ↦ f p.time p.space) →
        Controlled α (H * C) (cylinder x (R / 2) T)
          (elapsedHessian G) :=
  exists_weighted_radius K hc hK ha hl D hR₀

variable [SigmaCompactSpace X]

example (hb : IsKahler b)
    {U : Set X} (hu : IsOpen U) (e : Chart n X) (L : EU ≃L[ℝ] V) (o : EU)
    {R' : ℝ} (hr : r < R') (hs : MapsTo L (Metric.closedBall o R') e.val.target)
    (hin : ∀ y ∈ Metric.closedBall o R', e.val.symm (L y) ∈ U)
    {N : ℝ} (hN : 0 < N) (ha : 0 < α) (hl : α < 1) (hR₀ : 0 < R₀) :
    let estimate := fun (a : ↥(closedForms n X)) (ε : ℝ) (R H : ℝ≥0) ↦
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn a w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ (x : EU) (s : ℝ) (T : ℝ≥0), Metric.closedBall x (R : ℝ) ⊆ Metric.closedBall o r →
      ε ≤ s → 0 < T → T ≤ R^2 → ENNReal.ofReal (s + T) < τ →
      let g := fun t ↦ metricMatrix (w (s + t)) e
      let G := fun t ↦ g t ∘ L
      let u := fun t y ↦ t • G t y
      let f := fun t y ↦ t • metricHeatSource (G t y) (fderiv ℝ (g t) (L y)) + G t y
      ∀ C : ℝ≥0, Controlled α C (cylinder x R T) (lower u) →
        Controlled α C (cylinder x R T) (fun p ↦ f p.time p.space) →
        Controlled α (H * C) (cylinder x (R / 2) T) (elapsedHessian G)
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ≥0, 0 < R ∧ R < R₀ ∧ ∃ H : ℝ≥0,
      ∀ a : ↥(closedForms n X), IsKahler a → estimate a ε R H) ∧
    (∀ a : ↥(closedForms n X), IsKahler a →
      ∃ R : ℝ≥0, 0 < R ∧ R < R₀ ∧ ∃ H : ℝ≥0, estimate a 0 R H) :=
  weighted_hessian_of_comparison hb hu e L o hr hs hin hN ha hl hR₀

example (hb : IsKahler b) {U : Set X} (hu : IsOpen U) (e : Chart n X)
    (L : EU ≃L[ℝ] V) (o : EU) {R' : ℝ} (hr : r < R')
    (hs : MapsTo L (Metric.closedBall o R') e.val.target)
    (hin : ∀ y ∈ Metric.closedBall o R', e.val.symm (L y) ∈ U)
    {N ε : ℝ} (hN : 0 < N) (ha : 0 < α) (hl : α < 1) (hR₀ : 0 < R₀) (hε : 0 < ε) :
    ∃ R : ℝ≥0, 0 < R ∧ R < R₀ ∧ ∃ H : ℝ≥0,
      ∀ a : ↥(closedForms n X), IsKahler a →
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn a w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ (x : EU) (s : ℝ) (T : ℝ≥0), Metric.closedBall x (R : ℝ) ⊆ Metric.closedBall o r →
      ε ≤ s → 0 < T → T ≤ R^2 → ENNReal.ofReal (s + T) < τ →
      let g := fun t ↦ metricMatrix (w (s + t)) e
      let G := fun t ↦ g t ∘ L
      let u := fun t y ↦ t • G t y
      let f := fun t y ↦ t • metricHeatSource (G t y) (fderiv ℝ (g t) (L y)) + G t y
      ∀ C : ℝ≥0, Controlled α C (cylinder x R T) (lower u) →
        Controlled α C (cylinder x R T) (fun p ↦ f p.time p.space) →
        ∀ v u : EU, ‖fderiv ℝ (fderiv ℝ (G T)) x v u‖ ≤
          ((H : ℝ) * C / T) * ‖v‖ * ‖u‖ := by
  obtain ⟨R,hR,hRR,H,hH⟩ :=
    (weighted_hessian_of_comparison hb hu e L o hr hs hin hN ha hl hR₀).1 ε hε
  refine ⟨R,hR,hRR,H,?_⟩
  intro a ha' τ w hw hc x s T hx h₁ h₂ h₃ h₄ g G u f C hu hf v y
  have h := hH a ha' τ w hw hc x s T hx h₁ h₂ h₃ h₄ C hu hf
  have hp : parabolicPoint (T : ℝ) x ∈ cylinder x (R / 2) T :=
    ⟨⟨T.coe_nonneg,le_rfl⟩,Metric.mem_closedBall_self (R / 2 : ℝ≥0).coe_nonneg⟩
  exact hessian_apply_le h hp (NNReal.coe_pos.mpr h₂) v y

end KAWA.OpenDomain.WeightedClient
