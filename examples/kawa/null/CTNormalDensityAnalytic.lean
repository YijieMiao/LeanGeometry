module

public import CTNormalDensity
public import LeanGeometry.Geometry.Complex.AnalyticOperations
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option

/-!
# Analyticity of the non-immersive locus

A determinant of the differential after any linear projection is a
multilinear function of the rows of the projection. Thus the finitely
many projections that select coordinates detect exactly the same zero
set as all linear projections. The equations in overlapping charts need
not be identical, since they all detect the intrinsic rank condition.
-/

public section
noncomputable section
namespace KAWA.CT
open Set Filter IsManifold Matrix
open scoped ContDiff Topology Manifold

variable {m n : ℕ}
local notation "V(" d ")" => (Fin d → ℂ)
local notation "J(" d ")" => 𝓘(ℂ,V(d))

/-- Choose `m` coordinate functionals on the target, allowing repetition. -/
@[expose] def rowProjection (s : Fin m → Fin n) : V(n) →ₗ[ℂ] V(m) :=
  LinearMap.pi fun i ↦ (Pi.basisFun ℂ (Fin n)).dualBasis (s i)

/-- Vanishing of all maximal minors, including the case of an empty
family when the target is a point and the source has positive dimension. -/
theorem not_injective_iff_rowProjection (D : V(m) →L[ℂ] V(n)) :
    ¬ Function.Injective D ↔
      ∀ s : Fin m → Fin n, projectedDet (rowProjection s) D = 0 := by
  refine ⟨fun h s ↦ by_contra fun hs ↦
    h ((injective_iff_exists_projectedDet_ne_zero _).mpr ⟨_, hs⟩), ?_⟩
  intro h hi
  obtain ⟨L, hL⟩ := (injective_iff_exists_projectedDet_ne_zero _).mp hi
  let T : Module.Dual ℂ V(n) →ₗ[ℂ] V(m) :=
    { toFun := fun l j ↦ l (D (Pi.single j 1))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let B : (Fin m → Module.Dual ℂ V(n)) →ₘₗ[ℂ] ℂ :=
    detRowAlternating.toMultilinearMap.compLinearMap fun _ ↦ T
  have he (l : Fin m → Module.Dual ℂ V(n)) :
      B l = projectedDet (LinearMap.pi l) D := by
    have hm : LinearMap.toMatrix' ((LinearMap.pi l).comp D.toLinearMap) =
        Matrix.of (fun i ↦ T (l i)) := by
      refine Matrix.ext fun i j ↦ ?_
      rw [LinearMap.toMatrix'_apply]
      rfl
    rw [projectedDet, hm]
    rfl
  have hB : B = 0 := by
    apply Module.Basis.ext_multilinear (fun _ ↦ (Pi.basisFun ℂ (Fin n)).dualBasis)
    intro s
    rw [he]
    exact h s
  let l := fun i : Fin m ↦ (LinearMap.proj i : V(m) →ₗ[ℂ] ℂ).comp L
  have hl : LinearMap.pi l = L := by
    ext x i
    rfl
  apply hL
  rw [← hl, ← he, hB, _root_.zero_apply]

variable {Y X : Type*}
  [TopologicalSpace Y] [ChartedSpace V(m) Y] [IsManifold J(m) ω Y]
  [TopologicalSpace X] [ChartedSpace V(n) X] [IsManifold J(n) ω X]
  (f : C^ω⟮J(m), Y; J(n), X⟯)

/-- The non-immersive points form an analytic subvariety in the sense of
KAWA §2.4. This also applies to maps that are nowhere immersive. -/
theorem analytic_noninjective_mfderiv [T2Space Y] [CompactSpace Y] :
    IsAnalyticSubvariety V(m) {y | ¬ Function.Injective (mfderiv J(m) J(n) f y)} := by
  refine ⟨(isOpen_injective_mfderiv f).isClosed_compl, ?_⟩
  intro x _
  let e := achart V(m) x
  let d := achart V(n) (f x)
  let U := e.val.source ∩ f ⁻¹' d.val.source
  let F := d.val ∘ f ∘ e.val.symm
  have hd (y : Y) (hy : y ∈ U) : f (e.val.symm (e.val y)) ∈ d.val.source := by
    rw [e.val.left_inv hy.1]
    exact hy.2
  let G := fun (s : Fin m → Fin n) (y : Y) ↦
    projectedDet (rowProjection s) (fderiv ℂ F (e.val y))
  have hG (s : Fin m → Fin n) : MDifferentiableOn J(m) 𝓘(ℂ,ℂ) (G s) U := by
    intro y hy
    have hc : ContDiffAt ℂ ω F (e.val y) :=
      contDiffAt_holomorphic_chart f e d (e.val.map_source hy.1) (hd y hy)
    have hA := analyticAt_projectedDet_fderiv hc (rowProjection s)
    exact ((mdifferentiableAt_iff_differentiableAt.mpr hA.differentiableAt).comp y
      (mdifferentiableAt_atlas (I := J(m)) e.property hy.1)).mdifferentiableWithinAt
  have hcrit (y : Y) (hy : y ∈ U) :
      ¬ Function.Injective (mfderiv J(m) J(n) f y) ↔ ∀ s, G s y = 0 := by
    have hi := injective_fderiv_chart_iff f e d (e.val.map_source hy.1) (hd y hy)
    rw [e.val.left_inv hy.1] at hi
    rw [← hi]
    exact not_injective_iff_rowProjection _
  let I := Option (Fin m → Fin n)
  let H : I → Y → ℂ := fun i ↦ i.elim (fun _ ↦ 0) G
  let σ := (Fintype.equivFin I).symm
  refine ⟨U, e.val.open_source.inter (d.val.open_source.preimage f.contMDiff.continuous),
    ⟨mem_chart_source _ _, mem_chart_source _ _⟩,
    Fintype.card I, Fintype.card_pos, H ∘ σ, ?_, ?_⟩
  · intro i
    change MDifferentiableOn _ _ (H (σ i)) U
    cases σ i with
    | none => exact mdifferentiableOn_const
    | some s => exact hG s
  ext y
  change (¬ Function.Injective (mfderiv J(m) J(n) f y) ∧ y ∈ U) ↔
    y ∈ U ∧ ∀ i, H (σ i) y = 0
  rw [and_comm, σ.forall_congr_right (q := fun j ↦ H j y = 0)]
  refine and_congr_right fun hy ↦ (hcrit y hy).trans ?_
  refine ⟨?_, fun h i ↦ h (some i)⟩
  rintro h (_ | i)
  · rfl
  · exact h i

end KAWA.CT
