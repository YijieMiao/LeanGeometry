module

import ShiftTrial
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Matrix Set Filter
open scoped Manifold Topology ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 2400000


set_option maxSynthPendingDepth 3
assert_no_sorry KAWA.exists_shift_trial
#print axioms KAWA.exists_shift_trial

example (g₀ : KahlerMetric n X) :
    ∃ (c : ℝ) (hc : 0 < c) (s : Finset X) (e : X → Chart n X) (K U : X → Set (Fin n → ℂ)),
      (∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
        IsCompact (closure (U i))) ∧
      (∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target) ∧
      (∀ y, ∃ i ∈ s, y ∈ (e i).val.source ∧ (e i).val y ∈ interior (K i)) ∧
      ∃ S : ℝ, 1 < S ∧ ∃ ψ : ℝ → FunR,
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) S ∧ ψ 0 = 0 ∧
        let g := fun t : ℝ ↦ c • g₀.val + t • (-ricciForm g₀.val g₀.property) + ddC n X (ψ t)
        let Ω := kahlerVolume (c • g₀.val) (g₀.property.smul hc)
        let H : X × ℝ → ℝ := fun p ↦ derivWithin (fun r ↦ ψ r p.1) (Ico 0 S) p.2 -
          kahlerLog (g p.2) Ω p.1
        (∀ t ∈ Ico 0 S, IsKahler (g t)) ∧ SmoothScalarFamily (n := n) H S ∧
        (∀ x, H (x,0) = 0) ∧
        ∀ α : ℝ, 0 < α → α < 1 →
          let A := fun p : ChartPoints s K ↦ metricMatrix (g p.2.val.1) (e p.1) p.2.val.2
          ∃ (F : ↥(potentialDomain s e K U α) → ↥(chartForcing s e K α))
            (L : ↥(potentialDomain s e K U α) ≃L[ℝ] ↥(chartForcing s e K α)),
            (∀ v (p : ChartPoints s K), (L v).val.1 (chartPoint e p) = chartHeat A v p) ∧
            ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ u : ↥(potentialDomain s e K U α),
            ContDiffAt ℝ ∞ F u ∧
            (∀ z, ‖L.symm (fderiv ℝ F u z) - z‖ ≤ (1/2 : ℝ) * ‖z‖) ∧
            (∀ᶠ v in 𝓝 u, ∀ p : ChartPoints s K,
              let Y := chartLevi (fun y ↦ potentialValue v (y,p.2.val.1)) (e p.1) p.2.val.2
              (A p + Y).PosDef ∧ (F v).val.1 (chartPoint e p) =
                v.val.2.1.val.1 (chartPoint e p) - Real.log ((A p + Y).det.re / (A p).det.re)) ∧
            (∀ p : X × ↥(Icc (0 : ℝ) 1), (F u).val.1 p =
              rightTimeShift ε (fun t ↦ H (p.1,t)) p.2 - H (p.1,p.2)) ∧
            ε < 1 ∧
            (∀ x, ψ 0 x + potentialValue u (x,0) = 0) ∧
            (∀ p : ChartPoints s K,
              let x := (chartPoint e p).1
              let t := p.2.val.1
              let Y := chartLevi (fun y ↦ potentialValue u (y,t)) (e p.1) p.2.val.2
              (A p + Y).PosDef ∧ (t ≤ ε →
                HasDerivWithinAt (fun r ↦ ψ r x + potentialValue u (x,r))
                  (kahlerLog (g t) Ω x + Real.log ((A p + Y).det.re / (A p).det.re))
                  (Icc 0 ε) t)) ∧
            ∀ T : ℝ, ∀ hT : 0 < T, T ≤ ε →
              (∀ i ∈ s, ∀ x ∈ interior (K i),
                ∃ (b : V → ↥(potentialDomain s e K U α)) (Φ : V × ↥(potentialDomain s e K U α) → ↥(chartForcing s e K α)), b 0 = u ∧
                  (fun w ↦ Φ (0,w)) =ᶠ[𝓝 u] F ∧ ContDiffAt ℝ ∞ Φ (0,u) ∧ ContinuousAt b 0 ∧
                  ∀ᶠ a in 𝓝 0, Φ (a,b a) = Φ (0,b 0) ∧ ∀ t : ↥(Icc (0 : ℝ) T),
                    potentialValue (b a) ((e i).val.symm x,t.val) =
                      potentialValue u ((e i).val.symm (x+a),t.val)) →
              ∃! w, SolvesKRF (mul_pos (inv_pos.mpr hc) hT) g₀ w :=
  exists_shift_trial g₀

end KAWA
