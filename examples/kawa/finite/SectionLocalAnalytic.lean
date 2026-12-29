module

public import SectionLocalExceptional
public import SectionBlowdownLimit
public import LeanGeometry.Geometry.Complex.AnalyticOperations
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The exceptional section as an irreducible analytic curve

An affine chart of the sphere parametrizes a dense part of the section.
The identity theorem on disks excludes a proper analytic decomposition.
The ambient atlas cuts out the section by a single coordinate.
-/

public section
noncomputable section
namespace KAWA
open Set Filter IsManifold
open scoped ContDiff Manifold Topology ENNReal

set_option maxHeartbeats 500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

section IdentityPrinciple

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
local notation "V" => (Fin n → ℂ)

/-- A holomorphic curve parametrized by the complex plane whose image locally
lies in an analytic set must lie entirely in that set. -/
private theorem analytic_curve_subset {A : Set X} (ha : IsAnalyticSubvariety V A)
    {f : ℂ → X} (hf : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,V) f)
    (hne : (interior (f ⁻¹' A)).Nonempty) : range f ⊆ A := by
  have h : IsClosed (interior (f ⁻¹' A)) := by
    apply isClosed_of_closure_subset
    intro z hz
    obtain ⟨W,ho,hw,N,_,g,hg,he⟩ := ha.local_equations (f z)
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
      ((ho.preimage hf.continuous).mem_nhds (show z ∈ f ⁻¹' W from hw))
    have hball := Metric.isOpen_ball (x := z) (ε := r)
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hz _
      (hball.mem_nhds (Metric.mem_ball_self hr))
    have hzero (i : Fin N) : EqOn (g i ∘ f) 0 (Metric.ball z r) := by
      have hd : MDifferentiableOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) (g i ∘ f) (Metric.ball z r) :=
        (hg i).comp hf.mdifferentiableOn hs
      apply (hd.differentiableOn.analyticOnNhd hball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball z r).isPreconnected hy
      filter_upwards [hball.mem_nhds hy,mem_interior_iff_mem_nhds.mp hy'] with t ht ht'
      exact (he _ (hs ht)).mp ht' i
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (hball.mem_nhds (Metric.mem_ball_self hr)) ?_)
    intro t ht
    exact (he _ (hs ht)).mpr fun i ↦ hzero i ht
  have he := IsClopen.eq_univ ⟨h,isOpen_interior⟩ hne
  rintro _ ⟨z,rfl⟩
  exact interior_subset (s := f ⁻¹' A) (show z ∈ interior (f ⁻¹' A) by rw [he]; trivial)

end IdentityPrinciple

namespace Ruled

local notation "V" => (Fin 2 → ℂ)
local notation "L" => (Fin 1 → ℂ)
local notation "P" => OnePoint ℂ

/-- A holomorphic chart straightening the exceptional section at each of its points.
The last coordinate vanishes precisely on the section, with no multiplicity. -/
theorem exceptional_regular {x : Surface} (hx : x ∈ range exceptional) :
    ∃ e : Chart 2 Surface, x ∈ e.val.source ∧ e.val.target = univ ∧
      ∀ y ∈ e.val.source, y ∈ range exceptional ↔ e.val y 1 = 0 := by
  obtain ⟨u,rfl⟩ := hx
  let i := sphereIndex (achart L u)
  let e := chart i false
  have hu : exceptional u ∈ e.val.source :=
    sectionMap_mem false (achart L u) u (mem_chart_source _ _)
  refine ⟨e,hu,target_eq _,?_⟩
  intro y hy
  rw [range_exceptional]
  change blowdown y = center ↔ _
  have he := exceptional_iff i (e.val y)
  rw [show (chart i false).val.symm (e.val y) = y from e.val.left_inv hy] at he
  exact he

/-- The locus is closed and locally the zero set of the second coordinate. -/
theorem exceptional_analytic : IsAnalyticSubvariety V (range exceptional) := by
  refine ⟨embedding_exceptional.isClosed_range,?_⟩
  intro x hx
  obtain ⟨e,hx',_,he⟩ := exceptional_regular hx
  refine ⟨e.val.source,e.val.open_source,hx',1,one_pos,fun _ y ↦ e.val y 1,?_,?_⟩
  · intro _ y hy
    have h := subset_maximalAtlas (I := 𝓘(ℂ,V)) (n := ω) e.property
    exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).mdifferentiableAt).comp y
      ((contMDiffAt_of_mem_maximalAtlas h hy).mdifferentiableAt (by simp))).mdifferentiableWithinAt
  ext y
  change (y ∈ range exceptional ∧ y ∈ e.val.source) ↔
    y ∈ e.val.source ∧ ∀ _ : Fin 1, e.val y 1 = 0
  constructor
  · exact fun h ↦ ⟨h.2,fun _ ↦ (he y h.2).mp h.1⟩
  exact fun h ↦ ⟨(he y h.1).mpr (h.2 0),h.1⟩

private theorem exceptional_affine :
    MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,V) (fun z : ℂ ↦ exceptional (z : P)) := by
  let ι : ℂ →L[ℂ] L := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℂ ℂ
  have he := subset_maximalAtlas (I := 𝓘(ℂ,L)) (n := ω) Sphere.finite.property
  intro z
  have hz : ι z ∈ Sphere.finite.val.target := by rw [Sphere.target_eq]; trivial
  have hι := (contMDiffAt_symm_of_mem_maximalAtlas he hz).comp z
    (contMDiffAt_iff_contDiffAt.mpr ι.contDiff.contDiffAt)
  exact (((sectionMap_contMDiff false) _).comp z hι).mdifferentiableAt (by simp)

/-- The exceptional section cannot split into two proper analytic subsets.
The dense affine parametrization reduces the claim to the identity theorem. -/
theorem exceptional_irreducible : IsIrreducibleAnalyticSubvariety V (range exceptional) := by
  refine ⟨exceptional_analytic,?_⟩
  rintro ⟨A,B,ha,hb,ha',hb',he⟩
  let f := fun z : ℂ ↦ exceptional (z : P)
  have hf : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,V) f := exceptional_affine
  have hd (C : Set Surface) (hc : IsClosed C) (h : range f ⊆ C) : range exceptional ⊆ C := by
    have hsub : range ((↑) : ℂ → P) ⊆ exceptional ⁻¹' C := by
      rintro _ ⟨z,rfl⟩
      exact h (mem_range_self (f := f) z)
    have hs := closure_minimal hsub (hc.preimage embedding_exceptional.continuous)
    rintro _ ⟨x,rfl⟩
    exact hs (OnePoint.denseRange_coe x)
  have hne : ¬ range f ⊆ B := by
    intro h
    apply hb'
    refine Subset.antisymm ?_ (hd _ hb.isClosed h)
    rw [he]
    exact subset_union_right
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := not_subset.mp hne
  have hU : (interior (f ⁻¹' A)).Nonempty := by
    refine ⟨z,mem_interior_iff_mem_nhds.mpr ?_⟩
    apply Filter.mem_of_superset ((hb.isClosed.isOpen_compl.preimage hf.continuous).mem_nhds hz)
    intro t ht
    have ht' : f t ∈ range exceptional := ⟨_,rfl⟩
    rw [he] at ht'
    exact ht'.resolve_right ht
  apply ha'
  refine Subset.antisymm ?_ (hd _ ha.isClosed (analytic_curve_subset ha hf hU))
  rw [he]
  exact subset_union_left

open Blowup

/-- Conjecture 4.4 holds for the class of Example 4.2. Here the singularity
set is precisely the irreducible smooth exceptional curve. -/
theorem singularitySet_analytic_example_4_2 {p : ↥(closedForms 2 Surface)}
    {w : ℝ → ↥(closedForms 2 Surface)} (hp : IsKahler p)
    (hc : classOf 2 Surface p = (4 : ℝ) • a - b)
    (hw : IsForwardMaximal p w (ENNReal.ofReal (1 / (2 * Real.pi)))) :
    let S := singularitySet w (1 / (2 * Real.pi))
    S = range exceptional ∧ IsAnalyticSubvariety V S ∧
      IsIrreducibleAnalyticSubvariety V S ∧
      ∀ x ∈ S, ∃ e : Chart 2 Surface, x ∈ e.val.source ∧ e.val.target = univ ∧
        ∀ y ∈ e.val.source, y ∈ S ↔ e.val y 1 = 0 := by
  intro S
  have h : S = range exceptional := Subset.antisymm (example_4_2_local hp hc hw).2
    (exceptional_subset_singularitySet hp hc hw)
  rw [h]
  exact ⟨rfl,exceptional_analytic,exceptional_irreducible,fun _ hx ↦ exceptional_regular hx⟩

end Ruled
end KAWA
