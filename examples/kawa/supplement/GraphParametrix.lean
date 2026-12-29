module

public import HeatContinuation
public import IntervalCorrection

/-!
# A short-time partition criterion for the Kähler heat equation

The partition and tolerance may depend on the frozen time. The graph
bounds must hold before choosing the forcing. Only the short strip is
used in evaluating the equations.
-/

public section
namespace KAWA
open Set Filter LeanGeometry
open scoped Topology Manifold ContDiff
set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1800000

local notation "J" => (Icc (0 : ℝ) 1)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
  {α S : ℝ} {w : ℝ → ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "P" => ChartPoints s K
local notation "D" => (potentialDomain s e K U α)
local notation "G" => (chartForcing s e K α)
local notation "H" => (chartPieces s K α)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "π" => (chartPoint (s := s) (K := K) e)


local notation "clip" => (projIcc (0 : ℝ) 1 zero_le_one)
local notation "Z" => (⟨0,by simp⟩ : ↥J)
variable {b : ↥(closedForms n X)}

/-- Localized approximate inverses on a short strip give a genuine
continuous linear inverse on the full unit interval. -/
theorem SmoothMetricFamily.exists_heat_equiv_of_short_cutoffs (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hα : 0 < α) (hl : α < 1)
    (hs : ∀ a : ↥J, ∃ (δ : ℝ) (I : Finset X) (ρ : ↥I → X → ℝ) (C r : ↥I → ℝ),
      0 < δ ∧ (∀ x, ∑ i, ρ i x = 1) ∧ (∀ i, 0 ≤ C i) ∧ (∀ i, 0 ≤ r i) ∧
      (∑ i, r i < 1) ∧ ∀ i, ∀ f : ↥G, ∃ u : ↥D, ∃ d : ↥G,
        ‖u‖ ≤ C i * ‖f‖ ∧ ‖d‖ ≤ r i * ‖f‖ ∧
        ∀ p : P, p.2.val.1 ≤ δ →
          chartHeat (fun q ↦ metricMatrix (w a.val) (e q.1) q.2.val.2) u p =
            ρ i (π p).1 * f.val.1 (π p) - d.val.1 (π p)) :
    ∃ F : ↥D ≃L[ℝ] ↥G, ∀ u (p : P), (F u).val.1 (π p) =
      chartHeat (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p := by
  refine (hw.exists_heat_operators hS hp hK hc ho hk hα hl).elim fun T h ↦ ?_
  apply hw.exists_heat_equiv hS hp hK hc ho hk hα hl
  intro a
  have he (u : ↥D) (p : P) : (T (a,a) u).val.1 (π p) =
      chartHeat (fun q ↦ metricMatrix (w a.val) (e q.1) q.2.val.2) u p := by
    refine (h.2 (a,a) u p).trans ?_
    unfold chartHeat
    dsimp only
    rw [max_eq_left (min_le_right _ _)]
  refine (hs a).elim fun δ hδ ↦ hδ.elim fun I hI ↦ hI.elim fun ρ hρ ↦
    hρ.elim fun C hC ↦ hC.elim fun r hr ↦ ?_
  have ht : Function.Surjective (T (a,a)) := by
    apply surjective_heat_of_initial_interval hα hc (T (a,a)) he hr.1
    apply solve_on_initial_interval hα hc ho hk _ δ ρ hr.2.1 C r hr.2.2.1
      hr.2.2.2.1 hr.2.2.2.2.1
    intro i f
    refine (hr.2.2.2.2.2 i f).elim fun u hu ↦ hu.elim fun d hd ↦
      ⟨u,-d,hd.1,(norm_neg d).le.trans hd.2.1,fun p hq ↦ ?_⟩
    exact (he u p).trans ((hd.2.2 p hq).trans (sub_eq_add_neg _ _))
  exact fun f ↦ (ht f).elim fun u hu ↦ ⟨u,fun p ↦
    (he u p).symm.trans (congrArg (fun y : ↥G ↦ y.val.1 (π p)) hu)⟩

end KAWA
