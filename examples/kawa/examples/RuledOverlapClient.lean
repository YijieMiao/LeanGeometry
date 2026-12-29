module

import RuledOverlap
import RuledGlue
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Topology Manifold
local notation "V" => (Fin 2 → ℂ)
local notation "Cov" => (V →L[ℝ] ℝ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

assert_no_sorry KAWA.Ruled.overlap_primitive

variable (w : ↥(closedForms 2 Surface)) (β : Bool → Bool → V → Cov)
  (hb : ∀ i j z, ContDiffAt ℝ ∞ (β i j) z)
  (hd : ∀ i j z u v, fderiv ℝ (β i j) z u v - fderiv ℝ (β i j) z v u =
    w.val (chart i j) z ![u,v])
  (hc : ∀ i j k z, (chart i j).val.symm z ∈ (chart k j).val.source → ∀ v,
    β i j z v = β k j ((chart k j).val ((chart i j).val.symm z))
      (fderiv ℂ ((chart k j).val ∘ (chart i j).val.symm) z v))

include hb hd hc in
example : ∃ F : Surface → ℝ,
    (∀ i (z : V), z 1 ≠ 0 → ContDiffAt ℝ ∞ (F ∘ param i false) z) ∧
    (∀ i (z : V), z 1 ≠ 0 → ∀ v, fderiv ℝ (F ∘ param i false) z v =
      β i false z v - β i true ((chart i true).val ((chart i false).val.symm z))
        (fderiv ℂ ((chart i true).val ∘ (chart i false).val.symm) z v)) :=
  overlap_primitive w β hb hd hc

include hb hd hc in
example : ∃ b : ↥(smoothOneForms 2 Surface),
    ∀ e z, z ∈ e.val.target → w.val e z = extDeriv (b.val e) z := by
  obtain ⟨F,hF,hdF⟩ := overlap_primitive w β hb hd hc
  exact glue_primitive w β hb hd hc F hF hdF

end KAWA.Ruled
