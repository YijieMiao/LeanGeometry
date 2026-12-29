module

import RuledGlue
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
local notation "Cov" => (V →L[ℝ] ℝ)
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

assert_no_sorry KAWA.Ruled.splitOverlap
#print axioms KAWA.Ruled.splitOverlap
assert_no_sorry KAWA.Ruled.splitOverlap_smooth
#print axioms KAWA.Ruled.splitOverlap_smooth
assert_no_sorry KAWA.Ruled.splitOverlap_eq
#print axioms KAWA.Ruled.splitOverlap_eq
assert_no_sorry KAWA.Ruled.splitOverlap_sub
#print axioms KAWA.Ruled.splitOverlap_sub
assert_no_sorry KAWA.Ruled.glue_primitive
#print axioms KAWA.Ruled.glue_primitive

example (F : Surface → ℝ)
    (hF : ∀ i (z : V), z 1 ≠ 0 → ContDiffAt ℝ ∞ (F ∘ param i false) z)
    (i j : Bool) (z : V) : ContDiffAt ℝ ∞ (splitOverlap F i j) z :=
  splitOverlap_smooth F hF i j z

example (F : Surface → ℝ) (i j k : Bool) (z : V)
    (h : (chart i j).val.symm z ∈ (chart k j).val.source) :
    splitOverlap F i j =ᶠ[𝓝 z] splitOverlap F k j ∘ ((chart k j).val ∘ (chart i j).val.symm) :=
  splitOverlap_eq F i j k z h

example (F : Surface → ℝ) (i : Bool) (z : V)
    (h : (chart i false).val.symm z ∈ (chart i true).val.source) :
    splitOverlap F i false =ᶠ[𝓝 z]
      (splitOverlap F i true ∘ ((chart i true).val ∘ (chart i false).val.symm)) + F ∘ param i false :=
  splitOverlap_sub F i z h

example
    (w : ↥(closedForms 2 Surface))
    (β : Bool → Bool → V → Cov)
    (hb : ∀ i j z, ContDiffAt ℝ ∞ (β i j) z)
    (hd : ∀ i j z u v, fderiv ℝ (β i j) z u v - fderiv ℝ (β i j) z v u =
      w.val (chart i j) z ![u,v])
    (hc : ∀ i j k z, (chart i j).val.symm z ∈ (chart k j).val.source → ∀ v,
      β i j z v = β k j ((chart k j).val ((chart i j).val.symm z))
        (fderiv ℂ ((chart k j).val ∘ (chart i j).val.symm) z v))
    (F : Surface → ℝ)
    (hF : ∀ i (z : V), z 1 ≠ 0 → ContDiffAt ℝ ∞ (F ∘ param i false) z)
    (hdF : ∀ i (z : V), z 1 ≠ 0 → ∀ v,
      fderiv ℝ (F ∘ param i false) z v =
        β i false z v - β i true ((chart i true).val ((chart i false).val.symm z))
          (fderiv ℂ ((chart i true).val ∘ (chart i false).val.symm) z v)) : IsExactForm w :=
  glue_primitive w β hb hd hc F hF hdF

example
    (w : ↥(closedForms 2 Surface))
    (β : Bool → Bool → V → Cov)
    (hb : ∀ i j z, ContDiffAt ℝ ∞ (β i j) z)
    (hd : ∀ i j z u v, fderiv ℝ (β i j) z u v - fderiv ℝ (β i j) z v u =
      w.val (chart i j) z ![u,v])
    (hc : ∀ i j k z, (chart i j).val.symm z ∈ (chart k j).val.source → ∀ v,
      β i j z v = β k j ((chart k j).val ((chart i j).val.symm z))
        (fderiv ℂ ((chart k j).val ∘ (chart i j).val.symm) z v))
    (F : Surface → ℝ)
    (hF : ∀ i (z : V), z 1 ≠ 0 → ContDiffAt ℝ ∞ (F ∘ param i false) z)
    (hdF : ∀ i (z : V), z 1 ≠ 0 → ∀ v,
      fderiv ℝ (F ∘ param i false) z v =
        β i false z v - β i true ((chart i true).val ((chart i false).val.symm z))
          (fderiv ℂ ((chart i true).val ∘ (chart i false).val.symm) z v)) :
    ∃ b : ↥(smoothOneForms 2 Surface),
      ∀ e z, z ∈ e.val.target → w.val e z = extDeriv (b.val e) z :=
  glue_primitive w β hb hd hc F hF hdF

end KAWA.Ruled
