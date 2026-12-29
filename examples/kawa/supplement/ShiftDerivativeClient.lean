module

import ShiftDerivative
import LeanGeometry.KahlerRicciFlow.HeatExtension
import Mathlib.Util.AssertNoSorry

assert_no_sorry LeanGeometry.spatial_jets_of_residual_shifts
#print axioms LeanGeometry.spatial_jets_of_residual_shifts
assert_no_sorry KAWA.potential_spatial_jets_of_residual_shifts
#print axioms KAWA.potential_spatial_jets_of_residual_shifts

namespace LeanGeometry
open Set Filter
open scoped ContDiff Topology NNReal

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {T : ℝ}
  {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
local notation "J" => Icc (0 : ℝ) T

example [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    {U : Set E} {u : E × ℝ → W} (D : Z ≃L[ℝ] Y) (F : Z → Y) (v : Z)
    (hF : ContDiffAt ℝ ∞ F v)
    (hd : ∀ z, ‖D.symm (fderiv ℝ F v z) - z‖ ≤ (1/2 : ℝ) * ‖z‖)
    (h : ∀ x ∈ U, ∃ (b : E → Z) (Φ : E × Z → Y) (L : Z →L[ℝ] C(↥J, W)),
      b 0 = v ∧ (fun w ↦ Φ (0,w)) =ᶠ[𝓝 v] F ∧ ContDiffAt ℝ ∞ Φ (0,v) ∧
      ContinuousAt b 0 ∧ ∀ᶠ a in 𝓝 0, Φ (a,b a) = Φ (0,b 0) ∧
        ∀ t : ↥J, L (b a) t = u (x+a,t.val)) :
    (∀ p ∈ U ×ˢ J, ContDiffAt ℝ ∞ (fun y ↦ u (y, p.2)) p.1) ∧
      ∀ k, ContinuousOn (fun p : E × ℝ ↦ iteratedFDeriv ℝ k (fun y ↦ u (y, p.2)) p.1)
        (U ×ˢ J) :=
  spatial_jets_of_residual_shifts D F v hF hd h

end LeanGeometry

namespace KAWA
open Set Filter LeanGeometry
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1600000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {α T : ℝ}

local notation "V" => (Fin n → ℂ)
local notation "D" => (potentialDomain s e K U α)
local notation "G" => (chartForcing s e K α)
local notation "J" => Icc (0 : ℝ) T

example
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < α) (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (L : ↥D ≃L[ℝ] ↥G) (F : ↥D → ↥G) (u : ↥D)
    (hF : ContDiffAt ℝ ∞ F u)
    (hd : ∀ z, ‖L.symm (fderiv ℝ F u z) - z‖ ≤ (1/2 : ℝ) * ‖z‖)
    (h : ∀ i ∈ s, ∀ x ∈ interior (K i),
      ∃ (b : V → ↥D) (Φ : V × ↥D → ↥G), b 0 = u ∧
        (fun w ↦ Φ (0,w)) =ᶠ[𝓝 u] F ∧ ContDiffAt ℝ ∞ Φ (0,u) ∧ ContinuousAt b 0 ∧
        ∀ᶠ a in 𝓝 0, Φ (a,b a) = Φ (0,b 0) ∧ ∀ t : ↥J,
          potentialValue (b a) ((e i).val.symm x,t.val) =
            potentialValue u ((e i).val.symm (x+a),t.val)) :
    ∀ i ∈ s,
      let v := fun p : V × ℝ ↦ potentialValue u ((e i).val.symm p.1, p.2)
      (∀ p ∈ interior (K i) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (fun y ↦ v (y, p.2)) p.1) ∧
      ∀ k, ContinuousOn (fun p : V × ℝ ↦ iteratedFDeriv ℝ k (fun y ↦ v (y, p.2)) p.1)
        (interior (K i) ×ˢ Icc 0 T) :=
  potential_spatial_jets_of_residual_shifts hc ha ho hk L F u hF hd h

open Matrix
open scoped Manifold ComplexOrder

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

-- Apply the result at the variation appearing in the evolution equation.
example {ε S : ℝ}
    (hT : 0 < T) (htε : T ≤ ε) (hε : ε ≤ 1) (hS : 1 < S)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (w₀ χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) {ψ : ℝ → FunR}
    (hψ : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) S)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < α) (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (L : ↥D ≃L[ℝ] ↥G) (F : ↥D → ↥G) (u : ↥D)
    (hF : ContDiffAt ℝ ∞ F u)
    (hd : ∀ z, ‖L.symm (fderiv ℝ F u z) - z‖ ≤ (1/2 : ℝ) * ‖z‖)
    (h : ∀ i ∈ s, ∀ x ∈ interior (K i),
      ∃ (b : V → ↥D) (Φ : V × ↥D → ↥G), b 0 = u ∧
        (fun w ↦ Φ (0,w)) =ᶠ[𝓝 u] F ∧ ContDiffAt ℝ ∞ Φ (0,u) ∧ ContinuousAt b 0 ∧
        ∀ᶠ a in 𝓝 0, Φ (a,b a) = Φ (0,b 0) ∧ ∀ t : ↥J,
          potentialValue (b a) ((e i).val.symm x,t.val) =
            potentialValue u ((e i).val.symm (x+a),t.val)) :
    let g := fun t : ℝ ↦ w₀ + t • χ + ddC n X (ψ t)
    (∀ t ∈ Ico 0 S, IsKahler (g t)) →
    SmoothScalarFamily (n := n) (fun p : X × ℝ ↦
      derivWithin (fun r ↦ ψ r p.1) (Ico 0 S) p.2 - kahlerLog (g p.2) Ω p.1) S →
    (∀ p : ChartPoints s K,
      let t := p.2.val.1
      let x := (chartPoint e p).1
      let A := metricMatrix (g t) (e p.1) p.2.val.2
      let Y := chartLevi (fun y ↦ potentialValue u (y,t)) (e p.1) p.2.val.2
      (A + Y).PosDef ∧ (t ≤ ε →
        HasDerivWithinAt (fun r ↦ ψ r x + potentialValue u (x,r))
          (kahlerLog (g t) Ω x + Real.log ((A + Y).det.re / A.det.re)) (Icc 0 ε) t)) →
    SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1 + potentialValue u p) T := by
  intro g hg hH he
  exact smoothScalarFamily_of_trial_spatial_jets hT htε hε hS hK hc w₀ χ Ω hψ
    (potentialValue u) hg hH he
    (potential_spatial_jets_of_residual_shifts hc ha ho hk L F u hF hd h)

end KAWA
