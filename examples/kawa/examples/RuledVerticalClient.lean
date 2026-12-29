module

import RuledVertical
import Mathlib.Util.AssertNoSorry

/-! # Vertical scaling and compatibility of the integrated kernel -/

noncomputable section
namespace KAWA.Ruled
open Set Projectivization
open scoped LinearAlgebra.Projectivization Topology Manifold ContDiff
local notation "V" => (Fin 2 → ℂ)
local notation "W" => (Fin 3 → ℂ)
local notation "Q" => ℙ ℂ (Fin 2 → ℂ)
local notation "R" => ℙ ℂ (Fin 3 → ℂ)
local notation "P" => OnePoint ℂ
local notation "U" => (Fin 1 → ℂ)
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example (z : V) : horizontal z = ![z 0,0] ∧ vertical z = ![0,z 1] ∧
    horizontal z + vertical z = z :=
  ⟨horizontal_apply z,vertical_apply z,DFunLike.congr_fun horizontal_add_vertical z⟩

example (w : ↥(closedForms 2 Surface)) (i j k : Bool) (z : V)
    (hz : (chart i j).val.symm z ∈ (chart k j).val.source) (v : V) (t : ℝ) :
    kernel (w.val (chart i j)) horizontal vertical z t v =
    kernel (w.val (chart k j)) horizontal vertical ((chart k j).val ((chart i j).val.symm z)) t
      (fderiv ℂ ((chart k j).val ∘ (chart i j).val.symm) z v) :=
  kernel_change w i j k z hz v t

example (w : ↥(closedForms 2 Surface)) (i j k : Bool) (z : V)
    (hz : (chart i j).val.symm z ∈ (chart k j).val.source) (v : V) :
    (∫ t : ℝ in (0:ℝ)..1, kernel (w.val (chart i j)) horizontal vertical z t v) =
    (∫ t : ℝ in (0:ℝ)..1, kernel (w.val (chart k j)) horizontal vertical
      ((chart k j).val ((chart i j).val.symm z)) t
      (fderiv ℂ ((chart k j).val ∘ (chart i j).val.symm) z v)) := by
  exact intervalIntegral.integral_congr (fun t _ ↦ kernel_change w i j k z hz v t)

assert_no_sorry KAWA.Ruled.horizontal
assert_no_sorry KAWA.Ruled.vertical
assert_no_sorry KAWA.Ruled.horizontal_apply
assert_no_sorry KAWA.Ruled.vertical_apply
assert_no_sorry KAWA.Ruled.horizontal_add_vertical
assert_no_sorry KAWA.Ruled.segment_apply
assert_no_sorry KAWA.Ruled.segment_overlap
assert_no_sorry KAWA.Ruled.segment_change
assert_no_sorry KAWA.Ruled.vertical_change
assert_no_sorry KAWA.Ruled.segment_change_deriv
assert_no_sorry KAWA.Ruled.kernel_change

#print axioms KAWA.Ruled.horizontal
#print axioms KAWA.Ruled.vertical
#print axioms KAWA.Ruled.horizontal_apply
#print axioms KAWA.Ruled.vertical_apply
#print axioms KAWA.Ruled.horizontal_add_vertical
#print axioms KAWA.Ruled.segment_apply
#print axioms KAWA.Ruled.segment_overlap
#print axioms KAWA.Ruled.segment_change
#print axioms KAWA.Ruled.vertical_change
#print axioms KAWA.Ruled.segment_change_deriv
#print axioms KAWA.Ruled.kernel_change

end KAWA.Ruled
