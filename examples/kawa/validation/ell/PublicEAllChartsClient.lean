module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # Independent chart transfer and evaluation of the positive density -/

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

example (hp : IsKahler p)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (u f : X → ℝ)
    (hs : ∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z)
    (h : ∀ i : ↥s, ∀ z ∈ K i,
      (metricMatrix p (e i) z + chartLevi u (e i) z).PosDef ∧
      Real.log ((metricMatrix p (e i) z + chartLevi u (e i) z).det.re /
        (metricMatrix p (e i) z).det.re) = f ((e i).val.symm z)) :
    ∀ j : Chart n X, ∀ z ∈ j.val.target, (metricMatrix p j z + chartLevi u j z).PosDef ∧
      Real.log ((metricMatrix p j z + chartLevi u j z).det.re / (metricMatrix p j z).det.re) =
        f (j.val.symm z) :=
  positive_slices_global hp hK hc u f hs h

example (hp : IsKahler p)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (u f : X → ℝ)
    (hs : ∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z)
    (h : ∀ i : ↥s, ∀ z ∈ K i,
      (metricMatrix p (e i) z + chartLevi u (e i) z).PosDef ∧
      Real.log ((metricMatrix p (e i) z + chartLevi u (e i) z).det.re /
        (metricMatrix p (e i) z).det.re) = f ((e i).val.symm z))
    (x : X) (j : Chart n X) (hx : x ∈ j.val.source) :
    (metricMatrix p j (j.val x) + chartLevi u j (j.val x)).det.re =
      Real.exp (f x) * (metricMatrix p j (j.val x)).det.re := by
  have hz := j.val.map_source hx
  obtain ⟨hq, he⟩ := positive_slices_global hp hK hc u f hs h j _ hz
  have hd := metricMatrix_det_pos hp j hz
  rw [j.val.left_inv hx] at he
  rw [← he, Real.exp_log (div_pos (Complex.pos_iff.mp hq.det_pos).1 hd),
    div_mul_cancel₀ _ hd.ne']

assert_no_sorry KAWA.Elliptic.positive_slices_global
#print axioms KAWA.Elliptic.positive_slices_global

end KAWA.Elliptic
