module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # Recovering the complex Laplacian at terminal time -/

section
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

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

example (hp : IsKahler p) (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (u : FunR) (v : ↥D) (hv : ∀ x (t : ↥J), v.val.1 (x,t) = t.val * u x) (q : P) :
    chartHeat (fun r : P ↦ metricMatrix p (e r.1) r.2.val.2) v q =
      u (π q).1 - q.2.val.1 * metricTrace hp (ddC n X u) (π q).1 :=
  chartHeat_time_mul hp hK u v hv q

example (hp : IsKahler p)
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < a) (hl : a < 1) (u : FunR) :
    ∃ v : ↥D, (∀ x (t : ↥J), v.val.1 (x,t) = t.val * u x) ∧
      ∀ q : P, q.2.val.1 = 1 →
        (T v).val.1 (π q) - chartHeat (fun r : P ↦ metricMatrix p (e r.1) r.2.val.2) v q =
          metricTrace hp (ddC n X u) (π q).1 := by
  obtain ⟨v,hv⟩ := exists_time_mul hU hK hc ha hl u
  refine ⟨v,hv,fun q hq ↦ ?_⟩
  have ht : (T v).val.1 (π q) = u (π q).1 :=
    potentialTime_eq_of_time_mul u v hv (π q).1 (π q).2
  rw [ht, chartHeat_time_mul hp hK u v hv q, hq, one_mul, sub_sub_cancel]

assert_no_sorry KAWA.Elliptic.chartHeat_time_mul
#print axioms KAWA.Elliptic.chartHeat_time_mul

end KAWA.Elliptic
