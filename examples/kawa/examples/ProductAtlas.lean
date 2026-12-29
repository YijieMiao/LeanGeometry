module

public import ProjectiveAtlas
import Mathlib.Tactic.FinCases

/-!
# Product affine charts for KAWA Example 3.15

Identify the pair of affine coordinates with the two entries in ℂ². Each chart
has target the whole vector space. Coordinate changes are diagonal and consist
of either the identity or inversion on each factor.
-/

public section
noncomputable section
namespace KAWA.SphereProduct
open Set
open scoped Manifold ContDiff
local notation "P" => OnePoint ℂ
local notation "S" => (OnePoint ℂ × OnePoint ℂ)
local notation "U" => (Fin 1 → ℂ)
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1000000

/-- Projection onto either copy of the Riemann sphere. -/
@[expose] def projection (i : Fin 2) (x : S) : P := ![x.1,x.2] i

/-- Coordinate projection expressed in the one-dimensional model. -/
@[expose] def coord (i : Fin 2) (z : V) : U := fun _ ↦ z i

@[expose] def coordL (i : Fin 2) : V →L[ℂ] U :=
  ContinuousLinearMap.pi (fun _ ↦ ContinuousLinearMap.proj i)

theorem coordL_apply (i : Fin 2) (z : V) : coordL i z = coord i z := rfl

theorem projection_continuous (i : Fin 2) : Continuous (projection i) := by
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private theorem mem_source {d : Fin 2 → Chart 1 P} {x : S}
    (hx : x ∈ (d 0).val.source ×ˢ (d 1).val.source) (i : Fin 2) :
    projection i x ∈ (d i).val.source := by
  fin_cases i
  · exact hx.1
  · exact hx.2

/-- The product chart of a pair of standard affine charts. -/
@[expose] def productChart (d : Fin 2 → Chart 1 P) : OpenPartialHomeomorph S V where
  toFun x i := (d i).val (projection i x) 0
  invFun z := ((d 0).val.symm (coord 0 z),(d 1).val.symm (coord 1 z))
  source := (d 0).val.source ×ˢ (d 1).val.source
  target := univ
  map_source' _ _ := mem_univ _
  map_target' z _ := by
    constructor
    · exact (d 0).val.map_target (by rw [Sphere.target_eq]; trivial)
    · exact (d 1).val.map_target (by rw [Sphere.target_eq]; trivial)
  left_inv' x hx := by
    apply Prod.ext
    · exact (congrArg (d 0).val.symm (Sphere.extV ((d 0).val x.1))).trans
        ((d 0).val.left_inv hx.1)
    · exact (congrArg (d 1).val.symm (Sphere.extV ((d 1).val x.2))).trans
        ((d 1).val.left_inv hx.2)
  right_inv' z _ := by
    funext i
    have ht (j : Fin 2) : coord j z ∈ (d j).val.target := by rw [Sphere.target_eq]; trivial
    fin_cases i
    · exact congrFun ((d 0).val.right_inv (ht 0)) 0
    · exact congrFun ((d 1).val.right_inv (ht 1)) 0
  open_source := (d 0).val.open_source.prod (d 1).val.open_source
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_pi.mpr fun i ↦ (continuous_apply (0 : Fin 1)).continuousAt.comp
      (((d i).val.continuousAt (mem_source (d := d) hx i)).comp
        (projection_continuous i).continuousAt)
  continuousOn_invFun := by
    have hc (i : Fin 2) : Continuous (fun z : V ↦ (d i).val.symm (coord i z)) := by
      have h := (d i).val.continuousOn_symm
      rw [Sphere.target_eq,continuousOn_univ] at h
      exact h.comp (coordL i).continuous
    exact ((hc 0).prodMk (hc 1)).continuousOn

instance instCharted : ChartedSpace V S where
  atlas := range productChart
  chartAt x := productChart (fun i ↦ achart U (projection i x))
  mem_chart_source x := ⟨mem_chart_source U x.1,mem_chart_source U x.2⟩
  chart_mem_atlas _ := ⟨_,rfl⟩

/-- The factor chart in a chosen product chart. -/
@[expose] def side (e : Chart 2 S) : Fin 2 → Chart 1 P :=
  (show ∃ d, productChart d = e.val from e.property).choose

theorem productChart_side (e : Chart 2 S) : productChart (side e) = e.val :=
  (show ∃ d, productChart d = e.val from e.property).choose_spec

theorem target_eq (e : Chart 2 S) : e.val.target = univ := by
  rw [← productChart_side e]
  rfl

theorem projection_symm (e : Chart 2 S) (i : Fin 2) (z : V) :
    projection i (e.val.symm z) = (side e i).val.symm (coord i z) := by
  rw [← productChart_side e]
  fin_cases i <;> rfl

theorem coord_apply (e : Chart 2 S) (i : Fin 2) (x : S) :
    coord i (e.val x) = (side e i).val (projection i x) := by
  rw [← productChart_side e]
  exact Sphere.extV _

theorem coord_mem (e f : Chart 2 S) (z : V) (h : e.val.symm z ∈ f.val.source)
    (i : Fin 2) : (side e i).val.symm (coord i z) ∈ (side f i).val.source := by
  rw [← projection_symm]
  rw [← productChart_side f] at h
  exact mem_source (d := side f) h i

theorem coord_transition (e f : Chart 2 S) (i : Fin 2) :
    coord i ∘ (f.val ∘ e.val.symm) =
      ((side f i).val ∘ (side e i).val.symm) ∘ coord i := by
  funext z
  rw [Function.comp_apply,Function.comp_apply,coord_apply,projection_symm]
  rfl

private theorem contDiff_transition (e f : Chart 1 P) (z : U)
    (h : e.val.symm z ∈ f.val.source) : ContDiffAt ℂ ω (f.val ∘ e.val.symm) z := by
  rcases Sphere.transition e f z h with he|⟨h0,he⟩
  · rw [he]
    exact contDiffAt_id
  rw [he]
  exact contDiffAt_pi.mpr fun _ ↦ (contDiffAt_apply ℂ (fun _ : Fin 1 ↦ ℂ) 0 z).inv h0

theorem transition_smooth (e f : Chart 2 S) (z : V)
    (h : e.val.symm z ∈ f.val.source) : ContDiffAt ℂ ω (f.val ∘ e.val.symm) z := by
  apply contDiffAt_pi.mpr
  intro i
  have hc : ContDiffAt ℂ ω (coord i ∘ (f.val ∘ e.val.symm)) z := by
    rw [coord_transition]
    exact (contDiff_transition _ _ _ (coord_mem e f z h i)).comp z (coordL i).contDiff.contDiffAt
  exact contDiffAt_pi.mp hc 0

instance instManifold : IsManifold 𝓘(ℂ,V) ω S := by
  apply isManifold_of_contDiffOn
  intro e f he hf z hz
  exact (transition_smooth ⟨e,he⟩ ⟨f,hf⟩ z hz.1.2).contDiffWithinAt

theorem coord_fderiv (e f : Chart 2 S) (z : V) (h : e.val.symm z ∈ f.val.source)
    (i : Fin 2) (v : V) :
    coord i (fderiv ℂ (f.val ∘ e.val.symm) z v) =
      fderiv ℂ ((side f i).val ∘ (side e i).val.symm) (coord i z) (coord i v) := by
  have hd := ((transition_smooth e f z h).differentiableAt (by simp)).hasFDerivAt
  have hi := ((contDiff_transition _ _ _ (coord_mem e f z h i)).differentiableAt
    (by simp)).hasFDerivAt
  have he : coordL i ∘ (f.val ∘ e.val.symm) =
      ((side f i).val ∘ (side e i).val.symm) ∘ coordL i := coord_transition e f i
  have ha := ((coordL i).hasFDerivAt.comp z hd).fderiv
  rw [he] at ha
  exact DFunLike.congr_fun (ha.symm.trans (hi.comp z (coordL i).hasFDerivAt).fderiv) v

theorem «change» (e f : Chart 2 S) (z : V) (h : e.val.symm z ∈ f.val.source)
    (i : Fin 2) :
    (f.val (e.val.symm z) i = z i ∧ ∀ v, fderiv ℂ (f.val ∘ e.val.symm) z v i = v i) ∨
    (z i ≠ 0 ∧ f.val (e.val.symm z) i = (z i)⁻¹ ∧
      ∀ v, fderiv ℂ (f.val ∘ e.val.symm) z v i = -(v i) / (z i)^2) := by
  have he := congrFun (congrFun (coord_transition e f i) z) 0
  have hd (v : V) := congrFun (coord_fderiv e f z h i v) 0
  rcases Sphere.change _ _ _ (coord_mem e f z h i) with ⟨h₁,h₂⟩|⟨h₀,h₁,h₂⟩
  · exact Or.inl ⟨he.trans (congrFun h₁ 0),fun v ↦ (hd v).trans (congrFun (h₂ _) 0)⟩
  exact Or.inr ⟨h₀,he.trans h₁,fun v ↦ (hd v).trans (h₂ _)⟩

end KAWA.SphereProduct
