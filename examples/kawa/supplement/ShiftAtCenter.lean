module

public import MovingRHS
public import ShiftBranch
public import ShiftEquation
public import ShiftPair

/-!
# Actual localized translations for the KAWA trial

Construct an outer and inner cutoff, lift the moving right hand side,
patch the equation, solve by the Banach implicit function theorem, and
identify the branch using the maximum principle.
-/

public section
namespace KAWA.LocalShift
open Set Filter LeanGeometry KAWA.Cutoff Matrix
open scoped NNReal Topology ContDiff Matrix.Norms.Elementwise ComplexOrder Manifold
open DifferentialGeometry.Analysis.Schauder

set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxSynthPendingDepth 3

variable {n : ℕ} {ι : Type} [Fintype ι] {α : ℝ≥0}
local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "J" => Icc (0 : ℝ) 1
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
local notation "D" => (potentialDomain s e K U (α : ℝ))
variable {S ε T : ℝ}
  {g : ℝ → ↥(closedForms n X)} {H : X × ℝ → ℝ}

variable [Nonempty ι] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
local notation "Z" => (chartForcing s e K (α : ℝ))

/-- Construct both witnesses requested by the spatial regularity step
at every center and for every prefix strictly shorter than the unit interval. -/
theorem exists_localized_shift (L : EU ≃L[ℝ] V)
    (ha : 0 < α) (hl : α < 1) (ho : ∀ j, IsOpen (U j)) (hk : ∀ j, K j ⊆ U j)
    (hK : ∀ j, IsCompact (K j) ∧ K j ⊆ (e j).val.target)
    (hcov : ∀ y, ∃ j ∈ s, y ∈ (e j).val.source ∧ (e j).val y ∈ interior (K j))
    (hS : 1 < S) (he : 0 ≤ ε)
    (hg : SmoothMetricFamily g S) (hp : ∀ t ∈ J, IsKahler (g t))
    (hH : SmoothScalarFamily (n := n) H S) (h₀ : ∀ y, H (y,0) = 0)
    (u : ↥D) (F : ↥D → ↥Z) (D₀ : ↥D ≃L[ℝ] ↥Z)
    (hF : ContDiffAt ℝ ∞ F u)
    (hd : ∀ z, ‖D₀.symm (fderiv ℝ F u z) - z‖ ≤ (1/2 : ℝ) * ‖z‖)
    (hFv : ∀ᶠ v in 𝓝 u, ∀ p : ChartPoints s K,
      let A := metricMatrix (g p.2.val.1) (e p.1) p.2.val.2
      let B := A + chartLevi (fun y ↦ potentialValue v (y,p.2.val.1)) (e p.1) p.2.val.2
      B.PosDef ∧ (F v).val.1 (chartPoint e p) =
        v.val.2.1.val.1 (chartPoint e p) - Real.log (B.det.re / A.det.re))
    (hFu : ∀ p : X × ↥J, (F u).val.1 p =
      rightTimeShift ε (fun t => H (p.1,t)) p.2 - H (p.1,p.2))
    (i : ↥s) (x : V) (hx : x ∈ interior (K i)) (hT : T < 1) :
    ∃ (b : V → ↥D) (Φ : V × ↥D → ↥Z), b 0 = u ∧
      (fun w ↦ Φ (0,w)) =ᶠ[𝓝 u] F ∧ ContDiffAt ℝ ∞ Φ (0,u) ∧ ContinuousAt b 0 ∧
      ∀ᶠ a in 𝓝 0, Φ (a,b a) = Φ (0,b 0) ∧ ∀ t : ↥(Icc (0 : ℝ) T),
        potentialValue (b a) ((e i).val.symm x,t.val) =
          potentialValue u ((e i).val.symm (x+a),t.val) := by
  refine exists_shift_branch L ho hk hcov (show 0 < (α : ℝ) from ha) u F D₀ hF hd i x hT ?_
  refine (exists_shift_pair L hx).elim fun r h => h.elim fun R h =>
    h.elim fun hr h => h.elim fun hm h => h.elim fun χ h => h.elim fun η h =>
    h.elim fun hc h => h.elim fun hb h => h.elim fun hs h => h.elim fun hx' h =>
    h.elim fun hη h => h.elim fun hηs hη₁ => ?_
  let y := L.symm x
  have hm' : MapsTo L (Metric.closedBall y (r : ℝ)) (K i) :=
    hm.mono_left (Metric.closedBall_subset_closedBall hr.le)
  let Y := fun p : X × ↥J => rightTimeShift ε (fun t => H (p.1,t)) p.2 - H (p.1,p.2)
  refine (exists_moving_rhs L ho hk i (hK i).2 y hr hm hc hb hs ha hl hS he hg hp hH h₀
    u (fun p => (hFv.self_of_nhds p).1)).elim fun W hW => ?_
  exact exists_shift_equation y r L ha hl.le ho hk hK hcov i hm' hc hb hs hx'
    hη hηs hη₁ g hp Y u F hF hFv hFu W hW.1 hW.2

end KAWA.LocalShift
