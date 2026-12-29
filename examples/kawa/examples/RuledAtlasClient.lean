module

import RuledJac
import RuledIndex
import RuledCone
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.Ruled
open Set Projectivization
open scoped LinearAlgebra.Projectivization Topology Manifold ContDiff
local notation "V" => (Fin 2 → ℂ)
local notation "W" => (Fin 3 → ℂ)
local notation "Q" => ℙ ℂ (Fin 2 → ℂ)
local notation "R" => ℙ ℂ (Fin 3 → ℂ)

example : CompactSpace Surface := inferInstance
example : T2Space Surface := inferInstance
example : ConnectedSpace Surface := inferInstance
example : SecondCountableTopology Surface := inferInstance
example : IsManifold 𝓘(ℂ,V) ω Surface := inferInstance

example (x : Surface) : x.val.1.rep 0 * x.val.2.rep 1 = x.val.1.rep 1 * x.val.2.rep 0 :=
  x.property

example (p : R) (hp : p ≠ center) : ∃! x, blowdown x = p := by
  obtain ⟨x,hx⟩ := blowdown_surjective p
  exact ⟨x,hx,fun y hy ↦ blowdown_injective_off_center y x (hy ▸ hp) (hy.trans hx.symm)⟩

example : ∃ f : ↥(blowdown ⁻¹' {center}ᶜ) ≃ₜ ↥({center}ᶜ : Set R),
    ∀ x, (f x).val = blowdown x.val := ⟨punctured,punctured_apply⟩

example : Topology.IsClosedEmbedding exceptional ∧ range exceptional = blowdown ⁻¹' {center} :=
  ⟨embedding_exceptional,range_exceptional⟩

example (z w : ℂ) :
    blowdown ((chart false false).val.symm ![z,w]) =
      mk ℂ ![w,w*z,1] (by simp) ∧
    blowdown ((chart true false).val.symm ![z,w]) =
      mk ℂ ![w*z,w,1] (by simp) :=
  ⟨blowdown_first z w, blowdown_second z w⟩

example (z : ℂ) :
    exceptional (Sphere.reciprocal.val.symm (fun _ ↦ z)) =
      (chart false false).val.symm ![z,0] ∧
    exceptional (Sphere.finite.val.symm (fun _ ↦ z)) =
      (chart true false).val.symm ![z,0] :=
  ⟨exceptional_first z,exceptional_second z⟩

example (e : Chart 2 Surface) : ∃ i, e = chart i (fiberIndex e) := by
  obtain ⟨i,j,rfl⟩ := chart_cases e
  exact ⟨i,by rw [fiberIndex_chart]⟩

example (z : V) (h : z 0 ≠ 0) :
    (chart true false).val ((chart false false).val.symm z) = ![(z 0)⁻¹,z 0 * z 1] ∧
    chartJac (chart false false) (chart true false) z = -1 / z 0 := by
  have hm : (chart false false).val.symm z ∈ (chart true false).val.source := by
    rw [overlap]
    simp [direction,baseSlot,slot,point,h]
  refine ⟨transition_first z,?_⟩
  rw [jac _ _ _ _ _ hm]
  simp [direction,baseSlot,slot,point]

example (i : Bool) (z : V) (h : z 1 ≠ 0) :
    (chart i true).val ((chart i false).val.symm z) = ![z 0,(z 1)⁻¹] ∧
    chartJac (chart i false) (chart i true) z = -1 / (z 1)^2 := by
  have hm : (chart i false).val.symm z ∈ (chart i true).val.source := by
    rw [overlap]
    cases i <;> simp [direction,baseSlot,slot,point,h]
  refine ⟨transition_fiber i z,?_⟩
  rw [jac _ _ _ _ _ hm]
  cases i <;> simp [direction,baseSlot,slot,point]

example (b c : ↥(closedForms 2 Surface))
    (hb : ∀ (i j : Bool) z, metricMatrix b (chart i j) z = baseM z)
    (hc : ∀ (i j : Bool) z, metricMatrix c (chart i j) z = ambientM j z)
    (r s : ℝ) (h : r • classOf 2 Surface b + s • classOf 2 Surface c ∈ kahlerCone 2 Surface) :
    0 < r ∧ 0 < s := by
  rw [← map_smul,← map_smul,← map_add] at h
  exact positive_coefficients b c hb hc r s h

assert_no_sorry KAWA.Ruled.projective_t2
assert_no_sorry KAWA.Ruled.projective_compact
assert_no_sorry KAWA.Ruled.rep_ne_mk
assert_no_sorry KAWA.Ruled.open_nonvanishing
assert_no_sorry KAWA.Ruled.ratio
assert_no_sorry KAWA.Ruled.ratio_mk
assert_no_sorry KAWA.Ruled.continuousAt_ratio
assert_no_sorry KAWA.Ruled.incidence
assert_no_sorry KAWA.Ruled.Surface
assert_no_sorry KAWA.Ruled.incident_mk_iff
assert_no_sorry KAWA.Ruled.closed_incidence
assert_no_sorry KAWA.Ruled.instCompact
assert_no_sorry KAWA.Ruled.instHausdorff
assert_no_sorry KAWA.Ruled.base
assert_no_sorry KAWA.Ruled.blowdown
assert_no_sorry KAWA.Ruled.continuous_base
assert_no_sorry KAWA.Ruled.continuous_blowdown
assert_no_sorry KAWA.Ruled.center
assert_no_sorry KAWA.Ruled.exceptional
assert_no_sorry KAWA.Ruled.exceptional_base
assert_no_sorry KAWA.Ruled.blowdown_exceptional
assert_no_sorry KAWA.Ruled.range_exceptional
assert_no_sorry KAWA.Ruled.embedding_exceptional
assert_no_sorry KAWA.Ruled.baseSlot
assert_no_sorry KAWA.Ruled.slot
assert_no_sorry KAWA.Ruled.patch
assert_no_sorry KAWA.Ruled.coords
assert_no_sorry KAWA.Ruled.direction
assert_no_sorry KAWA.Ruled.point
assert_no_sorry KAWA.Ruled.direction_ne
assert_no_sorry KAWA.Ruled.point_ne
assert_no_sorry KAWA.Ruled.param
assert_no_sorry KAWA.Ruled.patch_iff
assert_no_sorry KAWA.Ruled.param_mem
assert_no_sorry KAWA.Ruled.coords_param
assert_no_sorry KAWA.Ruled.coords_param_self
assert_no_sorry KAWA.Ruled.param_coords
assert_no_sorry KAWA.Ruled.patch_open
assert_no_sorry KAWA.Ruled.continuousOn_coords
assert_no_sorry KAWA.Ruled.continuous_param
assert_no_sorry KAWA.Ruled.cover
assert_no_sorry KAWA.Ruled.affine
assert_no_sorry KAWA.Ruled.instCharted
assert_no_sorry KAWA.Ruled.chart
assert_no_sorry KAWA.Ruled.chart_cases
assert_no_sorry KAWA.Ruled.target_eq
assert_no_sorry KAWA.Ruled.chart_symm
assert_no_sorry KAWA.Ruled.overlap
assert_no_sorry KAWA.Ruled.transition
assert_no_sorry KAWA.Ruled.transition_first
assert_no_sorry KAWA.Ruled.transition_fiber
assert_no_sorry KAWA.Ruled.direction_smooth
assert_no_sorry KAWA.Ruled.point_smooth
assert_no_sorry KAWA.Ruled.transition_smooth
assert_no_sorry KAWA.Ruled.instManifold
assert_no_sorry KAWA.Ruled.instPathConnected
assert_no_sorry KAWA.Ruled.instSecondCountable
assert_no_sorry KAWA.Ruled.blowdown_first
assert_no_sorry KAWA.Ruled.blowdown_second
assert_no_sorry KAWA.Ruled.center_iff
assert_no_sorry KAWA.Ruled.exceptional_iff
assert_no_sorry KAWA.Ruled.exceptional_first
assert_no_sorry KAWA.Ruled.exceptional_second
assert_no_sorry KAWA.Ruled.trunc_ne
assert_no_sorry KAWA.Ruled.blowdown_surjective
assert_no_sorry KAWA.Ruled.base_off_center
assert_no_sorry KAWA.Ruled.blowdown_injective_off_center
assert_no_sorry KAWA.Ruled.punctured
assert_no_sorry KAWA.Ruled.punctured_apply
assert_no_sorry KAWA.Ruled.fiberIndex
assert_no_sorry KAWA.Ruled.fiberIndex_chart
assert_no_sorry KAWA.Ruled.derivative_base
assert_no_sorry KAWA.Ruled.derivative_fiber
assert_no_sorry KAWA.Ruled.jac
assert_no_sorry KAWA.Ruled.positive_on_curve
assert_no_sorry KAWA.Ruled.positive_exceptional
assert_no_sorry KAWA.Ruled.positive_fiber
assert_no_sorry KAWA.Ruled.positive_coefficients

#print axioms KAWA.Ruled.projective_t2
#print axioms KAWA.Ruled.projective_compact
#print axioms KAWA.Ruled.rep_ne_mk
#print axioms KAWA.Ruled.open_nonvanishing
#print axioms KAWA.Ruled.ratio
#print axioms KAWA.Ruled.ratio_mk
#print axioms KAWA.Ruled.continuousAt_ratio
#print axioms KAWA.Ruled.incidence
#print axioms KAWA.Ruled.Surface
#print axioms KAWA.Ruled.incident_mk_iff
#print axioms KAWA.Ruled.closed_incidence
#print axioms KAWA.Ruled.instCompact
#print axioms KAWA.Ruled.instHausdorff
#print axioms KAWA.Ruled.base
#print axioms KAWA.Ruled.blowdown
#print axioms KAWA.Ruled.continuous_base
#print axioms KAWA.Ruled.continuous_blowdown
#print axioms KAWA.Ruled.center
#print axioms KAWA.Ruled.exceptional
#print axioms KAWA.Ruled.exceptional_base
#print axioms KAWA.Ruled.blowdown_exceptional
#print axioms KAWA.Ruled.range_exceptional
#print axioms KAWA.Ruled.embedding_exceptional
#print axioms KAWA.Ruled.baseSlot
#print axioms KAWA.Ruled.slot
#print axioms KAWA.Ruled.patch
#print axioms KAWA.Ruled.coords
#print axioms KAWA.Ruled.direction
#print axioms KAWA.Ruled.point
#print axioms KAWA.Ruled.direction_ne
#print axioms KAWA.Ruled.point_ne
#print axioms KAWA.Ruled.param
#print axioms KAWA.Ruled.patch_iff
#print axioms KAWA.Ruled.param_mem
#print axioms KAWA.Ruled.coords_param
#print axioms KAWA.Ruled.coords_param_self
#print axioms KAWA.Ruled.param_coords
#print axioms KAWA.Ruled.patch_open
#print axioms KAWA.Ruled.continuousOn_coords
#print axioms KAWA.Ruled.continuous_param
#print axioms KAWA.Ruled.cover
#print axioms KAWA.Ruled.affine
#print axioms KAWA.Ruled.instCharted
#print axioms KAWA.Ruled.chart
#print axioms KAWA.Ruled.chart_cases
#print axioms KAWA.Ruled.target_eq
#print axioms KAWA.Ruled.chart_symm
#print axioms KAWA.Ruled.overlap
#print axioms KAWA.Ruled.transition
#print axioms KAWA.Ruled.transition_first
#print axioms KAWA.Ruled.transition_fiber
#print axioms KAWA.Ruled.direction_smooth
#print axioms KAWA.Ruled.point_smooth
#print axioms KAWA.Ruled.transition_smooth
#print axioms KAWA.Ruled.instManifold
#print axioms KAWA.Ruled.instPathConnected
#print axioms KAWA.Ruled.instSecondCountable
#print axioms KAWA.Ruled.blowdown_first
#print axioms KAWA.Ruled.blowdown_second
#print axioms KAWA.Ruled.center_iff
#print axioms KAWA.Ruled.exceptional_iff
#print axioms KAWA.Ruled.exceptional_first
#print axioms KAWA.Ruled.exceptional_second
#print axioms KAWA.Ruled.trunc_ne
#print axioms KAWA.Ruled.blowdown_surjective
#print axioms KAWA.Ruled.base_off_center
#print axioms KAWA.Ruled.blowdown_injective_off_center
#print axioms KAWA.Ruled.punctured
#print axioms KAWA.Ruled.punctured_apply
#print axioms KAWA.Ruled.fiberIndex
#print axioms KAWA.Ruled.fiberIndex_chart
#print axioms KAWA.Ruled.derivative_base
#print axioms KAWA.Ruled.derivative_fiber
#print axioms KAWA.Ruled.jac
#print axioms KAWA.Ruled.positive_on_curve
#print axioms KAWA.Ruled.positive_exceptional
#print axioms KAWA.Ruled.positive_fiber
#print axioms KAWA.Ruled.positive_coefficients

end KAWA.Ruled
