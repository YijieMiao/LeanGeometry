module

public import RuledBlowdown
public import LeanGeometry.Geometry.Kahler.KahlerClass
import Mathlib.Tactic.FinCases
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The two disjoint sections of the one-point blowup

The exceptional curve and the proper transform of the line Z = 0 both
have equation w = 0 in their own pair of affine charts. Their coordinate
differential is the inclusion of the first axis.
-/

public section
noncomputable section
namespace KAWA.Ruled
open Set Projectivization IsManifold Filter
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

@[expose] def includeLine : V →ₗ[ℂ] W where
  toFun z := ![z 0,z 1,0]
  map_add' z u := by ext i : 1; fin_cases i <;> simp
  map_smul' c z := by ext i : 1; fin_cases i <;> simp

theorem includeLine_injective : Function.Injective includeLine := by
  intro x y h
  ext i : 1
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1

/-- Proper transform of the projective line away from [0:0:1]. -/
@[expose] def hyperplane (x : P) : Surface := by
  let p := Sphere.projectiveHomeomorph x
  refine ⟨(p, Projectivization.map includeLine includeLine_injective p),?_⟩
  dsimp only [p]
  generalize Sphere.projectiveHomeomorph x = q
  induction q using Projectivization.ind with
  | h u hu =>
    rw [map_mk,incident_mk_iff]
    exact mul_comm _ _

@[expose] def sectionMap (j : Bool) : P → Surface := if j then hyperplane else exceptional

theorem sectionMap_base (j : Bool) (x : P) :
    base (sectionMap j x) = Sphere.projectiveHomeomorph x := by cases j <;> rfl

theorem sectionMap_false : sectionMap false = exceptional := rfl

theorem sectionMap_true : sectionMap true = hyperplane := rfl

theorem sectionMap_injective (j : Bool) : Function.Injective (sectionMap j) := by
  intro x y h
  apply Sphere.projectiveHomeomorph.injective
  rw [← sectionMap_base j,← sectionMap_base j y,h]

/-- Label the sphere charts consistently with A and B in the direction [A:B]. -/
@[expose] def sphereIndex (e : Chart 1 P) : Bool := by
  classical
  exact if e = Sphere.finite then true else false

@[simp] theorem sphereIndex_finite : sphereIndex Sphere.finite = true := by
  simp [sphereIndex]

@[simp] theorem sphereIndex_reciprocal : sphereIndex Sphere.reciprocal = false := by
  have h : Sphere.reciprocal ≠ Sphere.finite := by
    intro he
    have hx : OnePoint.infty ∈ Sphere.reciprocal.val.source := OnePoint.infty_ne_coe _
    rw [he,Sphere.finite_source] at hx
    exact hx rfl
  simp [sphereIndex,h]

/-- Embedding of an affine chart of a section as the line w = 0. -/
@[expose] def axis : U →L[ℂ] V :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj (0:Fin 1),0]

theorem axis_apply (z : U) : axis z = ![z 0,0] := by
  ext i : 1
  fin_cases i <;> rfl

theorem axis_injective : Function.Injective axis := by
  intro x y h
  have he : x 0 = y 0 := congrFun h 0
  ext i : 1
  fin_cases i
  exact he

theorem sectionMap_symm (j : Bool) (e : Chart 1 P) (z : U) :
    sectionMap j (e.val.symm z) = (chart (sphereIndex e) j).val.symm (axis z) := by
  rw [axis_apply]
  rcases Sphere.chart_cases e with rfl|rfl
  · rw [sphereIndex_finite]
    cases j
    · rw [sectionMap_false,← exceptional_second,Sphere.extV]
    apply Subtype.ext
    apply Prod.ext
    · exact Sphere.finite_homogeneous z
    change Projectivization.map includeLine includeLine_injective
      (OnePoint.equivProjectivization ℂ (Sphere.finite.val.symm z)) = _
    rw [Sphere.finite_homogeneous,map_mk]
    simp [chart_symm,param,point,includeLine]
  · rw [sphereIndex_reciprocal]
    cases j
    · rw [sectionMap_false,← exceptional_first,Sphere.extV]
    apply Subtype.ext
    apply Prod.ext
    · exact Sphere.reciprocal_homogeneous z
    change Projectivization.map includeLine includeLine_injective
      (OnePoint.equivProjectivization ℂ (Sphere.reciprocal.val.symm z)) = _
    rw [Sphere.reciprocal_homogeneous,map_mk]
    simp [chart_symm,param,point,includeLine]

theorem sectionMap_mem (j : Bool) (e : Chart 1 P) (x : P) (hx : x ∈ e.val.source) :
    sectionMap j x ∈ (chart (sphereIndex e) j).val.source := by
  rw [← e.val.left_inv hx,sectionMap_symm]
  exact param_mem _ _ _

theorem sectionMap_contMDiff (j : Bool) :
    ContMDiff 𝓘(ℂ,U) 𝓘(ℂ,V) ω (sectionMap j) := by
  intro x
  let e := achart U x
  let f := chart (sphereIndex e) j
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have he := subset_maximalAtlas (I := 𝓘(ℂ,U)) (n := ω) e.property
  have hf := subset_maximalAtlas (I := 𝓘(ℂ,V)) (n := ω) f.property
  have hz : axis (e.val x) ∈ f.val.target := by rw [target_eq];trivial
  apply ((contMDiffAt_symm_of_mem_maximalAtlas hf hz).comp x
    ((contMDiffAt_iff_contDiffAt.mpr axis.contDiff.contDiffAt).comp x
      (contMDiffAt_of_mem_maximalAtlas he hx))).congr_of_eventuallyEq
  filter_upwards [e.val.open_source.mem_nhds hx] with y hy
  exact (congrArg (sectionMap j) (e.val.left_inv hy).symm).trans (sectionMap_symm j e _)

theorem sectionMap_embedding (j : Bool) : Topology.IsClosedEmbedding (sectionMap j) :=
  (sectionMap_contMDiff j).continuous.isClosedEmbedding (sectionMap_injective j)

theorem sectionMap_coords (j : Bool) (e : Chart 1 P) {x : P} (hx : x ∈ e.val.source) :
    (chart (sphereIndex e) j).val (sectionMap j x) = axis (e.val x) := by
  have he := sectionMap_symm j e (e.val x)
  rw [e.val.left_inv hx] at he
  rw [he,OpenPartialHomeomorph.right_inv _ (by rw [target_eq]; trivial)]

theorem sectionMap_change (j : Bool) (e f : Chart 1 P) (z : U) (h : e.val.symm z ∈ f.val.source)
    (u : U) :
    fderiv ℂ ((chart (sphereIndex f) j).val ∘ (chart (sphereIndex e) j).val.symm) (axis z) (axis u) =
      axis (fderiv ℂ (f.val ∘ e.val.symm) z u) := by
  let E := chart (sphereIndex e) j
  let F := chart (sphereIndex f) j
  have hz : z ∈ e.val.target := by rw [Sphere.target_eq]; trivial
  have hx : E.val.symm (axis z) ∈ F.val.source := by
    rw [show E.val.symm (axis z) = sectionMap j (e.val.symm z) from (sectionMap_symm j e z).symm]
    exact sectionMap_mem j f _ h
  have hd := ((transition_smooth _ _ _ _ _ hx).differentiableAt (by simp)).hasFDerivAt
  have he := ((chart_change_contDiffAt e f hz h).differentiableAt (by simp)).hasFDerivAt
  have ht : (F.val ∘ E.val.symm) ∘ axis =ᶠ[𝓝 z] axis ∘ (f.val ∘ e.val.symm) := by
    filter_upwards [(e.val.continuousAt_symm hz).tendsto.eventually
      (f.val.open_source.eventually_mem h)] with y hy
    change F.val ((chart (sphereIndex e) j).val.symm (axis y)) = _
    rw [← sectionMap_symm]
    exact sectionMap_coords j f hy
  have ha := (hd.comp z axis.hasFDerivAt).fderiv
  have hb := (axis.hasFDerivAt.comp z he).fderiv
  exact DFunLike.congr_fun (ha.symm.trans ((ht.fderiv_eq (𝕜 := ℂ)).trans hb)) u

end KAWA.Ruled
