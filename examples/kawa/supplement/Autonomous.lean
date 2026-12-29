module

public import CutoffExtension
public import DimensionHeat
public import LeanGeometry.KahlerRicciFlow.HeatBounds

/-!
# Global zero-initial heat equation on a compact Kähler manifold

The metric on a frozen slice need not be spatially constant. No analytic
solution operator, Schauder bound or extension principle is assumed.
-/

public section
noncomputable section
namespace KAWA
open Set Filter LeanGeometry
open scoped Matrix.Norms.Elementwise NNReal Topology Manifold ContDiff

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

/-- Spatially varying autonomous equation, for all data on the atlas. -/
theorem exists_fixed_heat (hn : n ≠ 0) {m : ↥(closedForms n X)} (hp : IsKahler m)
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < α) (hl : α < 1) (f : ↥G) :
    ∃ u : ↥D, ∀ p : P, chartHeat (fun q ↦ metricMatrix m (e q.1) q.2.val.2) u p =
      f.val.1 (π p) := by
  obtain ⟨k,hk,⟨L⟩⟩ := exists_real_coordinates n hn
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let W := fun _ : ℝ ↦ m
  have hw : SmoothMetricFamily W 2 := by
    intro j t z _ hz
    exact ⟨fun p ↦ metricMatrix m j p.2,
      (metricMatrix_smooth m j hz).comp (f := Prod.snd) (t,z) contDiffAt_snd,
      EventuallyEq.rfl⟩
  let a : ℝ≥0 := ⟨α,ha.le⟩
  have ha' : 0 < a := ha
  have hl' : a < 1 := hl
  refine (hw.exists_heat_equiv_of_extension (s := s) (K := K) (e := e) (U := U)
    (α := a) L (by norm_num) (fun _ _ ↦ hp) hK hc (fun i ↦ (hU i).1)
    (fun i ↦ (hU i).2.1) ha' hl'
    (exists_cutoff_extension L hU hK hc ha' hl')).elim fun F hF ↦ ?_
  exact ⟨F.symm f,fun p ↦ (hF _ p).symm.trans
    (congrArg (fun b : ↥G ↦ b.val.1 (π p)) (F.apply_symm_apply f))⟩

end KAWA
