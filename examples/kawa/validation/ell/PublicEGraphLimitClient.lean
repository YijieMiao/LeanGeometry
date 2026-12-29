module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # Recovering the pointwise limit and its logarithmic equation -/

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
open scoped ComplexOrder
open KAWA.Mass
variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

example
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < a) (u : ℕ → FunR) (v : ℕ → ↥D)
    (hv : ∀ i x (t : ↥J), (v i).val.1 (x,t) = t.val * u i x)
    (w : ↥D) (ht : Tendsto v atTop (𝓝 w)) :
    let f := fun x ↦ w.val.1 (x,τ)
    (∀ x, Tendsto (fun i ↦ u i x) atTop (𝓝 (f x))) ∧
    (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (f ∘ j.val.symm) z) ∧
    ∀ i : ↥s, ∀ z ∈ K i, Tendsto (fun m ↦ chartLevi (u m) (e i) z) atTop
      (𝓝 (chartLevi f (e i) z)) :=
  graph_limit_chart hU hK hc ha u v hv w ht

example [NeZero n] [ConnectedSpace X] (hp : IsKahler p) (F : FunR)
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < a) (u : ℕ → FunR) (v : ℕ → ↥D)
    (hv : ∀ i x (t : ↥J), (v i).val.1 (x,t) = t.val * u i x)
    (w : ↥D) (ht : Tendsto v atTop (𝓝 w))
    (σ κ : ℕ → ℝ) (hs : ∀ i, σ i ∈ Icc (0 : ℝ) 1) (hk : ∀ i, 0 < κ i)
    (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = κ i * Real.exp (σ i * F x))
    {r : ℝ} (hr : Tendsto σ atTop (𝓝 r)) :
    let f := fun x ↦ w.val.1 (x,τ)
    (∀ x, Tendsto (fun i ↦ u i x) atTop (𝓝 (f x))) ∧
    (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (f ∘ j.val.symm) z) ∧
    ∃ b : ℝ, 0 < b ∧ Tendsto κ atTop (𝓝 b) ∧ ∀ j : Chart n X, ∀ z ∈ j.val.target,
      (metricMatrix p j z + chartLevi f j z).PosDef ∧
      Real.log ((metricMatrix p j z + chartLevi f j z).det.re /
        (metricMatrix p j z).det.re) = r * F (j.val.symm z) - (-Real.log b) :=
  graph_path_limit hp F hU hK hc ha u v hv w ht σ κ hs hk hq he hr

-- Regularity of positive C² solutions identifies this same limit as smooth.
example [NeZero n] [ConnectedSpace X] (hp : IsKahler p) (F : FunR)
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < a) (u : ℕ → FunR) (v : ℕ → ↥D)
    (hv : ∀ i x (t : ↥J), (v i).val.1 (x,t) = t.val * u i x)
    (w : ↥D) (ht : Tendsto v atTop (𝓝 w))
    (σ κ : ℕ → ℝ) (hs : ∀ i, σ i ∈ Icc (0 : ℝ) 1) (hk : ∀ i, 0 < κ i)
    (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = κ i * Real.exp (σ i * F x))
    {r : ℝ} (hr : Tendsto σ atTop (𝓝 r))
    (hreg : ∀ (r c : ℝ) (g : X → ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (g ∘ j.val.symm) z) →
      (∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix p j z + chartLevi g j z).PosDef ∧
        Real.log ((metricMatrix p j z + chartLevi g j z).det.re /
          (metricMatrix p j z).det.re) = r * F (j.val.symm z) - c) →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ g) :
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (fun x ↦ w.val.1 (x,τ)) := by
  have h := graph_path_limit hp F hU hK hc ha u v hv w ht σ κ hs hk hq he hr
  exact h.2.2.elim fun b hb ↦ hreg r (-Real.log b) _ h.2.1 hb.2.2

assert_no_sorry KAWA.Elliptic.graph_limit_chart
assert_no_sorry KAWA.Elliptic.graph_path_limit
#print axioms KAWA.Elliptic.graph_limit_chart
#print axioms KAWA.Elliptic.graph_path_limit

end KAWA.Elliptic
