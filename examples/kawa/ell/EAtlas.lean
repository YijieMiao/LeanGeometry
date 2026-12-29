module

public import YLinear
public import SmoothResidual
import LeanGeometry.KahlerRicciFlow.ShiftJets
import all LeanGeometry.KahlerRicciFlow.HeatBounds

/-! # A fixed finite cover for time-independent forcing

Choose the compact coordinate sets and their larger open neighborhoods
before choosing either the Hölder exponent or the smooth spatial datum.
The forcing agrees with the original function on the entire time interval.
-/

public section
noncomputable section
namespace KAWA.Elliptic
open Filter Set LeanGeometry
open scoped Topology Manifold ContDiff NNReal Matrix.Norms.Elementwise
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 480000
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "G" => (chartForcing s e K a)
local notation "D" => (potentialDomain s e K U a)
local notation "P" => ChartPoints s K
local notation "π" => (chartPoint (s := s) (K := K) e)
local notation "T" => (potentialTime (s := s) (e := e) (K := K) (U := U) (α := a))
local notation "τ" => (Subtype.mk 1 (right_mem_Icc.mpr zero_le_one) : ↥J)
open scoped ComplexOrder
open KAWA.Mass
variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- A single atlas works for all smooth, time-independent forcing terms
at every exponent in the open unit interval. -/
theorem atlas_forcing (n : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    [T2Space X] [CompactSpace X] :
    ∃ (s : Finset X) (e : X → Chart n X) (K U : X → Set (Fin n → ℂ)),
      (∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
        IsCompact (closure (U i))) ∧
      (∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target) ∧
      (∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i)) ∧
      ∀ a : ℝ, 0 < a → a < 1 → ∀ f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯,
        ∃ g : ↥(chartForcing s e K a), ∀ x t, g.val.1 (x, t) = f x := by
  obtain ⟨s, e, K, hK, hc⟩ := exists_compact_chart_cover n X
  choose U hU using fun i ↦ exists_open_between_and_isCompact_closure
    (hK i).1 (e i).val.open_target (hK i).2
  refine ⟨s, e, K, U, hU, hK, hc, ?_⟩
  intro a ha hl f
  obtain ⟨g, hg⟩ := smooth_forcing hK hc ha hl (fun p ↦ f p.1)
    (f.contMDiff.comp contMDiff_fst)
  exact ⟨g, fun x t ↦ hg (x, t)⟩

end KAWA.Elliptic
