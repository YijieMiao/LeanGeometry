module

import ScalarNormBasic
import LeanGeometry.KahlerRicciFlow.TerminalJets
import Mathlib.Util.AssertNoSorry

/-! Independent clients of the scalar norm, including a terminal limit. -/

noncomputable section
namespace KAWA
open Set RealChart
open scoped Manifold ContDiff

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

open Filter
open scoped Topology

assert_no_sorry scalarTensor
#print axioms scalarTensor
assert_no_sorry scalarSlots
#print axioms scalarSlots
assert_no_sorry scalarMixedAt
#print axioms scalarMixedAt
assert_no_sorry scalarMixedSize
#print axioms scalarMixedSize
assert_no_sorry scalarCKNorm
#print axioms scalarCKNorm
assert_no_sorry scalarTensor_smooth
#print axioms scalarTensor_smooth
assert_no_sorry scalarMixedSize_eq
#print axioms scalarMixedSize_eq
assert_no_sorry scalarMixedSize_sq_eq_contraction
#print axioms scalarMixedSize_sq_eq_contraction
assert_no_sorry scalarMixedAt_bound
#print axioms scalarMixedAt_bound
assert_no_sorry scalarCKNorm_le
#print axioms scalarCKNorm_le
assert_no_sorry scalarCKNorm_control
#print axioms scalarCKNorm_control
assert_no_sorry scalarCKNorm_bound
#print axioms scalarCKNorm_bound
assert_no_sorry scalarCKNorm_nonneg
#print axioms scalarCKNorm_nonneg
assert_no_sorry tendsto_scalarCKNorm_sub
#print axioms tendsto_scalarCKNorm_sub
assert_no_sorry scalarMixedSize_zero
#print axioms scalarMixedSize_zero
assert_no_sorry scalarCKNorm_zero
#print axioms scalarCKNorm_zero
assert_no_sorry scalarMixedSize_bddAbove
#print axioms scalarMixedSize_bddAbove
assert_no_sorry scalarMixedSize_le_scalarCKNorm
#print axioms scalarMixedSize_le_scalarCKNorm

example (f : FunR) (k : ℕ) :
    scalarCKNorm b f k =
      ∑ i ∈ ((Finset.range (k+1)) ×ˢ (Finset.range (k+1))).filter
        (fun j ↦ j.1 ≤ j.2 ∧ j.1+j.2 ≤ k),
        sSup (range (fun x : X ↦
          let e : Chart n X := ⟨chartAt V x,chart_mem_atlas _ _⟩
          mixedNorm (chartMetric b e (e.val x)) (chartJ n)
            (fun r : Fin (0 + (i.1+i.2)) ↦ decide (r.val < i.1))
            (covariantJet (christoffel (chartMetric b e))
              ((continuousMultilinearCurryFin0 ℝ V ℝ).symm ∘ (f ∘ e.val.symm))
              (i.1+i.2) (e.val x)))) := rfl

example (hb : IsKahler b) (f : FunR) (x : X) (k : ℕ) :
    |f x| ≤ scalarCKNorm b f k := by
  rw [← scalarMixedSize_zero hb f x]
  exact scalarMixedSize_le_scalarCKNorm hb f x le_rfl (Nat.zero_le _)

example (hb : IsKahler b) (k : ℕ) (P : FunR → Prop)
    (hP : ∀ (e : Chart n X) {K : Set V}, IsCompact K → K ⊆ e.val.target →
      ∀ j : ℕ, ∃ C : ℝ, ∀ f : FunR, P f → ∀ z ∈ K,
        ‖iteratedFDeriv ℝ j (f ∘ e.val.symm) z‖ ≤ C) :
    ∃ C : ℝ, ∀ f : FunR, P f → scalarCKNorm b f k ≤ C :=
  scalarCKNorm_bound hb k P hP

example (hb : IsKahler b) (f : FunR) (p q : ℕ)
    (e : Chart n X) {x : X} (he : x ∈ e.val.source) :
    ((scalarMixedSize b f p q x ^ 2 : ℝ) : ℂ) =
      hermitianContraction (metricMatrix b e (e.val x)) (scalarSlots p q)
        (coordinateComponent (scalarSlots p q)
          (covariantJet (christoffel (chartMetric b e)) (scalarTensor f e) (p+q) (e.val x))) :=
  scalarMixedSize_sq_eq_contraction hb f p q e he

example (hb : IsKahler b) (l : Filter ℝ) [l.NeBot] (φ : ℝ → FunR) (f : X → ℝ)
    (hp : ∀ x, Tendsto (fun t ↦ φ t x) l (𝓝 (f x)))
    (h : ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      ∃ C : ℝ, ∀ᶠ t in l, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (φ t ∘ e.val.symm) z‖ ≤ C) :
    ∃ g : FunR, (⇑g = f) ∧ ∀ k : ℕ, Tendsto (fun t ↦ scalarCKNorm b (φ t - g) k) l (𝓝 0) := by
  obtain ⟨hg,hlim⟩ := smooth_potential_of_pointwise l φ f hp h
  exact ⟨⟨f,hg⟩,rfl,fun k ↦ tendsto_scalarCKNorm_sub hb φ ⟨f,hg⟩ hlim k⟩

end KAWA
