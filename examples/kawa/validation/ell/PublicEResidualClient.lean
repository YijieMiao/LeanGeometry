module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # Projecting the actual smooth heat residual and its derivative -/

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

example (ha : 0 < a) (F : ↥D → ↥G) (L : ↥D ≃L[ℝ] ↥G)
    (hF : F 0 = 0) (hd : HasStrictFDerivAt F (L : ↥D →L[ℝ] ↥G) 0) :
    ∃ (H : (↥D × ℝ) → ↥G) (Q : (↥D × ℝ) →L[ℝ] ↥G),
      H 0 = 0 ∧ HasStrictFDerivAt H Q 0 ∧
      (∀ w x t, (H w).val.1 (x,t) = (T w.1 - F w.1).val.1 (x,τ) + w.2) ∧
      (∀ w x t, (Q w).val.1 (x,t) = (T w.1 - L w.1).val.1 (x,τ) + w.2) :=
  residual_slice ha F L hF hd

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {S : ℝ} {w : ℝ → ↥(closedForms n X)}

example (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < a) (hl : a < 1) :
    ∃ (H : (↥D × ℝ) → ↥G) (Q : (↥D × ℝ) →L[ℝ] ↥G),
      H 0 = 0 ∧ HasStrictFDerivAt H Q 0 ∧
      ∀ z x t r, (H z).val.1 (x,t) = (H z).val.1 (x,r) ∧
        (Q z).val.1 (x,t) = (Q z).val.1 (x,r) := by
  refine (hw.exists_smooth_heat_residual hS hp hU hK hc ha hl).elim fun F hF ↦
    hF.elim fun L hL ↦ ?_
  refine (residual_slice ha F L hL.1 hL.2.1).elim fun H hH ↦ hH.elim fun Q hQ ↦ ?_
  refine ⟨H,Q,hQ.1,hQ.2.1,fun z x t r ↦ ?_⟩
  exact ⟨(hQ.2.2.1 z x t).trans (hQ.2.2.1 z x r).symm,
    (hQ.2.2.2 z x t).trans (hQ.2.2.2 z x r).symm⟩

assert_no_sorry KAWA.Elliptic.residual_slice
#print axioms KAWA.Elliptic.residual_slice

end KAWA.Elliptic
