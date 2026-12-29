module

import SmoothBranch
import ShiftDerivative
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA
open Set Filter LeanGeometry
open scoped ComplexOrder Matrix.Norms.Elementwise NNReal Topology Manifold ContDiff

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 3000000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
  {α S : ℝ} {w : ℝ → ↥(closedForms n X)}
local notation "J" => (Icc (0 : ℝ) 1)
local notation "V" => (Fin n → ℂ)
local notation "G" => (chartForcing s e K α)
local notation "D" => (potentialDomain s e K U α)
local notation "P" => ChartPoints s K
local notation "π" => (chartPoint (s := s) (K := K) e)

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "T" => (potentialTime (s := s) (e := e) (K := K) (U := U) (α := α))

-- Test the handoff for the shifted forcing, retaining the actual
-- solution and its prescribed equation in the conclusion.
example (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < α) (hl : α < 1)
    {H : X × ℝ → ℝ} (hH : SmoothScalarFamily (n := n) H S) (h0 : ∀ x, H (x,0) = 0) :
    let A := fun q : P ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2
    ∃ (F : ↥D → ↥G) (L : ↥D ≃L[ℝ] ↥G),
      (∀ u (p : P), (L u).val.1 (π p) = chartHeat A u p) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ u : ↥D,
        (∀ p : X × ↥J, (F u).val.1 p =
          rightTimeShift ε (fun t ↦ H (p.1,t)) p.2 - H (p.1,p.2)) ∧
        (∀ᶠ v in 𝓝 u, ∀ p : P, (A p + chartLevi (fun x ↦ potentialValue v (x,p.2.val.1))
          (e p.1) p.2.val.2).PosDef ∧ (F v).val.1 (π p) = (T v).val.1 (π p) -
          Real.log ((A p + chartLevi (fun x ↦ potentialValue v (x,p.2.val.1))
            (e p.1) p.2.val.2).det.re / (A p).det.re)) ∧
        ((∀ i ∈ s, ∀ x ∈ interior (K i),
      ∃ (b : V → ↥D) (Φ : V × ↥D → ↥G), b 0 = u ∧
        (fun w ↦ Φ (0,w)) =ᶠ[𝓝 u] F ∧ ContDiffAt ℝ ∞ Φ (0,u) ∧ ContinuousAt b 0 ∧
        ∀ᶠ a in 𝓝 0, Φ (a,b a) = Φ (0,b 0) ∧ ∀ t : ↥(Icc (0 : ℝ) ε),
          potentialValue (b a) ((e i).val.symm x,t.val) =
            potentialValue u ((e i).val.symm (x+a),t.val)) →
    ∀ i ∈ s,
      let v := fun p : V × ℝ ↦ potentialValue u ((e i).val.symm p.1, p.2)
      (∀ p ∈ interior (K i) ×ˢ Icc 0 ε, ContDiffAt ℝ ∞ (fun y ↦ v (y, p.2)) p.1) ∧
      ∀ k, ContinuousOn (fun p : V × ℝ ↦ iteratedFDeriv ℝ k (fun y ↦ v (y, p.2)) p.1)
        (interior (K i) ×ˢ Icc 0 ε)) := by
  intro A
  refine (hw.exists_regular_branch hS hp hU hK hc ha hl hH h0).elim fun F hF ↦
    hF.elim fun L hL ↦ ⟨F,L,hL.1,?_⟩
  filter_upwards [hL.2] with ε hε
  exact hε.elim fun u h ↦ ⟨u,h.2.2.2.1,h.2.2.1,fun hs ↦
    potential_spatial_jets_of_residual_shifts hc ha (fun i ↦ (hU i).1)
      (fun i ↦ (hU i).2.1) L F u h.1 h.2.1 hs⟩

end KAWA
