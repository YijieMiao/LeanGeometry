module

import EJetConstraint
import ETraceSystem
import Mathlib.Util.AssertNoSorry

/-! # Testing the first-order reduction of a scalar Hessian equation -/

section
noncomputable section
namespace KAWA.Elliptic
open Set Filter MeasureTheory DifferentialGeometry.Analysis.Schauder
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 5

variable {n l : ℕ} {α ε lam : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "W" => EuclideanSpace ℝ (Fin l)
local notation "P" => (E →L[ℝ] W)
variable {U : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
  {Ψ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin l)) → ℝ}

local notation "D₁" => (E →L[ℝ] ℝ)
local notation "D₂" => (E →L[ℝ] D₁)

example (R : W ≃L[ℝ] (D₁ × ℝ)) (c : E) (H : D₂)
    (G : E × D₂ → ℝ) (hG : ContDiff ℝ ∞ G)
    {ι : Type} [Fintype ι] (a : ι → E)
    (h : ∀ A : D₂, fderiv ℝ G (c,H) (0,A) = ∑ i, A (a i) (a i)) :
    ∃ (F : P → ℝ) (b : E), ContDiff ℝ ∞ F ∧
      (∀ A : P, fderiv ℝ F 0 A = (∑ i, (R (A (a i))).1 (a i)) + (R (A b)).2) ∧
      (∀ (A : P) (x : E) (M : D₂),
        (∀ v, R (A v) = ((M-H) v, ⟪x-c,v⟫_ℝ)) → F A = G (x,M)) :=
  jet_constraint R c H G hG a h

-- The first-order regularity theorem applies as soon as the trace
-- directions span and the Hessian increments are symmetric.
example (hn : 1 ≤ n) (ha : 0 < α) (hb : α < 1) (ho : IsOpen U)
    (hu : isLocallyHolderCkAlpha 1 α u U)
    (R : W ≃L[ℝ] (D₁ × ℝ)) (c : E) (hc : c ∈ U) (M : E → D₂)
    (G : E × D₂ → ℝ) (hG : ContDiff ℝ ∞ G) (he : ∀ x ∈ U, G (x,M x) = 0)
    {ι : Type} [Fintype ι] (a : ι → E) (hsp : Submodule.span ℝ (range a) = ⊤)
    (h : ∀ A : D₂, fderiv ℝ G (c,M c) (0,A) = ∑ i, A (a i) (a i))
    (hm : ∀ x ∈ U, ∀ v w, M x v w = M x w v)
    (hr : ∀ x ∈ U, ∀ v, R (fderiv ℝ u x v) = ((M x - M c) v, ⟪x-c,v⟫_ℝ)) :
    ∃ V ∈ 𝓝 c, IsOpen V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ u V := by
  let L (i : ι) := (ContinuousLinearMap.apply ℝ ℝ (a i)).comp
    ((ContinuousLinearMap.fst ℝ D₁ ℝ).comp R.toContinuousLinearMap)
  let T := (ContinuousLinearMap.snd ℝ D₁ ℝ).comp R.toContinuousLinearMap
  have hz : fderiv ℝ u c = 0 := by
    ext1 v
    apply R.injective
    simp [hr c hc]
  obtain ⟨F,b,hF,hb',hFM⟩ := jet_constraint R c (M c) G hG a h
  have hzero (x : E) (hx : x ∈ U) : F (fderiv ℝ u x) = 0 :=
    (hFM _ _ _ (hr x hx)).trans (he x hx)
  refine smooth_of_trace_constraint hn ha hb ho hu hc hz hF hzero a L T ?_ ?_ ?_ b hb'
  · intro A hL hT
    have hd : Dense (Submodule.span ℝ (range a) : Set E) := by
      rw [hsp]
      exact dense_univ
    refine ContinuousLinearMap.ext_on hd ?_
    rintro _ ⟨j,rfl⟩
    apply R.injective
    rw [zero_apply, map_zero]
    refine Prod.ext (ContinuousLinearMap.ext_on hd ?_) (hT j)
    rintro _ ⟨i,rfl⟩
    exact hL i j
  · intro x hx i j
    change (R (fderiv ℝ u x (a j))).1 (a i) = (R (fderiv ℝ u x (a i))).1 (a j)
    simp only [hr x hx, sub_apply, hm x hx (a j) (a i), hm c hc (a j) (a i)]
  intro x hx v
  exact congrArg Prod.snd (hr x hx v)

assert_no_sorry KAWA.Elliptic.jet_constraint
#print axioms KAWA.Elliptic.jet_constraint

end KAWA.Elliptic
