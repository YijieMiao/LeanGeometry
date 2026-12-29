module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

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

example (hn : 1 ≤ n) (ha : 0 < α) (hb : α < 1) (ho : IsOpen U)
    (f : E → ℝ) (hf : ContDiffOn ℝ 2 f U)
    (hh : ∃ C : ℝ, ∀ x ∈ U, ∀ y ∈ U,
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ C * ‖x-y‖ ^ α)
    (c : E) (hc : c ∈ U) (G : E × D₂ → ℝ) (hG : ContDiff ℝ ∞ G)
    (he : ∀ x ∈ U, G (x,fderiv ℝ (fderiv ℝ f) x) = 0)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (h : ∀ H : D₂, fderiv ℝ G (c,fderiv ℝ (fderiv ℝ f) c) (0,H) =
      ∑ i, ∑ j, A i j * H (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j)) :
    ∃ V ∈ 𝓝 c, IsOpen V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ f V :=
  smooth_real_equation hn ha hb ho f hf hh c hc G hG he hA h

example (hn : 1 ≤ n) (ha : 0 < α) (hb : α < 1) (ho : IsOpen U)
    (f : E → ℝ) (hf : ContDiffOn ℝ 2 f U)
    (hh : ∃ C : ℝ, ∀ x ∈ U, ∀ y ∈ U,
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ C * ‖x-y‖ ^ α)
    (c : E) (hc : c ∈ U) (G : E × D₂ → ℝ)
    (hG : ∀ᶠ z in 𝓝 (c,fderiv ℝ (fderiv ℝ f) c), ContDiffAt ℝ ∞ G z)
    (he : ∀ x ∈ U, G (x,fderiv ℝ (fderiv ℝ f) x) = 0)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (h : ∀ H : D₂, fderiv ℝ G (c,fderiv ℝ (fderiv ℝ f) c) (0,H) =
      ∑ i, ∑ j, A i j * H (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j)) :
    ContDiffAt ℝ ∞ f c :=
  smooth_real_local hn ha hb ho f hf hh c hc G hG he hA h


assert_no_sorry block_positive
#print axioms block_positive
assert_no_sorry add_weak_corrections
#print axioms add_weak_corrections
assert_no_sorry smooth_of_trace_constraint
#print axioms smooth_of_trace_constraint
assert_no_sorry symbol_frame
#print axioms symbol_frame
assert_no_sorry smooth_real_equation
#print axioms smooth_real_equation
assert_no_sorry smooth_real_local
#print axioms smooth_real_local

end KAWA.Elliptic
