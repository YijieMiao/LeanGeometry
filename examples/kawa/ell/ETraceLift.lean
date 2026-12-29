module

public import EForce
public import ELift

/-! # Hölder compactness for stationary traces on a fixed atlas -/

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

/-- Realize the traces as fixed data in the full Hölder graph.
The given modulus on compact subcharts implies the Cauchy property. -/
theorem trace_forcing_cauchy (hp : IsKahler p)
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < a) (hl : a < 1)
    (u : ℕ → FunR) {f : X → ℝ}
    (ht : TendstoUniformly (fun j x ↦ metricTrace hp (ddC n X (u j)) x) f atTop)
    (hd : ∀ (c : Chart n X) (L : Set V), IsCompact L → L ⊆ c.val.target →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∀ z ∈ L,
        ‖fderiv ℝ (metricTrace hp (ddC n X (u j)) ∘ c.val.symm) z‖ ≤ C) :
    ∃ g : ℕ → ↥G, (∀ j x t, (g j).val.1 (x,t) = metricTrace hp (ddC n X (u j)) x) ∧
      CauchySeq g := by
  let w := fun j ↦ metricTrace hp (ddC n X (u j))
  choose v hv using fun j ↦ exists_time_mul hU hK hc ha hl (w j)
  let g (j) := T (v j)
  have hg (j x t) : (g j).val.1 (x,t) = w j x :=
    potentialTime_eq_of_time_mul (w j) (v j) (hv j) x t
  refine ⟨g,hg,forcing_cauchy (fun i ↦ (hU i).1) (fun i ↦ (hU i).2.1)
    (fun i ↦ (hK i).1) ha hl (fun j ↦ ⇑(w j)) g hg ?_ ht⟩
  intro i
  obtain ⟨C,hC,h⟩ := hd (e i) (closure (U i)) (hU i).2.2.2 (hU i).2.2.1
  refine ⟨C,hC,fun j z hz ↦ ?_⟩
  have hy := (hU i).2.2.1 (subset_closure hz)
  exact ⟨(smooth_in_chart (w j) (e i) hy).differentiableAt (by simp),h j _ (subset_closure hz)⟩

end KAWA.Elliptic
