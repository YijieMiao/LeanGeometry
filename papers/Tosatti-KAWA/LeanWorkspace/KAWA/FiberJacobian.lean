module

public import LeanWorkspace.KAWA.FiberAtlas
public import Mathlib.LinearAlgebra.Determinant

/-!
# The canonical transition determinant along a holomorphic fiber

In coordinates adapted to one and the same base chart, an ambient change
of coordinates fixes the base variables. Its derivative is block triangular.
On the actual fiber, the lower right block is the vertical derivative.
-/

public section
namespace KAWA

open Set Filter Function IsManifold Module
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n m d : ℕ}

private theorem base_fixed_det (A : (V(m) × V(d)) →ₗ[ℂ] (V(m) × V(d)))
    (B : V(d) →ₗ[ℂ] V(d)) (hf : ∀ t, (A t).1 = t.1) (hg : ∀ v, (A (0,v)).2 = B v) :
    LinearMap.det A = LinearMap.det B := by
  let b := Pi.basisFun ℂ (Fin m)
  let c := Pi.basisFun ℂ (Fin d)
  let C := Matrix.of fun i j ↦ (A (b j, 0)).2 i
  have he : LinearMap.toMatrix (b.prod c) (b.prod c) A =
      Matrix.fromBlocks 1 0 C (LinearMap.toMatrix c c B) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [LinearMap.toMatrix_apply, Basis.prod_apply, hf, hg, C, b, c, Matrix.one_apply,
        Pi.single_apply]
  rw [← LinearMap.det_toMatrix (b.prod c), he, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul, LinearMap.det_toMatrix]

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace V(n) X] [ChartedSpace V(m) Y]
  {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
  {z z' : OpenPartialHomeomorph X V(n)}
  {u u' : OpenPartialHomeomorph {p // f p = y} V(d)}

private theorem fixed_base_near (h : IsFiberSlice f y P z u) (h' : IsFiberSlice f y P z' u')
    {p : {p // f p = y}} (hp : p ∈ u.source) (hp' : p ∈ u'.source) :
    (fun t ↦ (P (z' (z.symm t))).1) =ᶠ[𝓝 (z p.val)] fun t ↦ (P t).1 := by
  have hpz := (h.2.2.1 _).mp hp
  have hpz' := (h'.2.2.1 _).mp hp'
  have ht := z.map_source hpz
  have hq : z.symm (z p.val) ∈ z'.source := by rwa [z.left_inv hpz]
  filter_upwards [z.open_target.eventually_mem ht, (z.continuousAt_symm ht).tendsto.eventually
    (z'.open_source.eventually_mem hq)] with t hv hv'
  have hi := ((h'.2.1 _ hv').2).trans ((h.2.1 _ (z.map_target hv)).2).symm
  rwa [z.right_inv hv] at hi

/-- Transition multipliers for the two canonical lines agree pointwise on
the overlap. The derivative of the slice change is computed from its values
on an open set in the fiber, including in relative dimension zero. -/
theorem fiber_transition_det (h : IsFiberSlice f y P z u) (h' : IsFiberSlice f y P z' u')
    {p : {p // f p = y}} (hp : p ∈ u.source) (hp' : p ∈ u'.source) :
    LinearMap.det (fderiv ℂ (z' ∘ z.symm) (z p.val)).toLinearMap =
      LinearMap.det (fderiv ℂ (u' ∘ u.symm) (u p)).toLinearMap := by
  let D := fderiv ℂ (z' ∘ z.symm) (z p.val)
  have hD : HasFDerivAt (z' ∘ z.symm) D (z p.val) :=
    ((analytic_maximal_transition h.1 h'.1 ((h.2.2.1 _).mp hp)
      ((h'.2.2.1 _).mp hp')).differentiableAt (by simp)).hasFDerivAt
  have hc := P.hasFDerivAt.comp (z p.val) hD
  rw [← LinearMap.det_conj D.toLinearMap P.toLinearEquiv]
  apply base_fixed_det
  · intro t
    have he := hc.fst.unique
      (P.hasFDerivAt.fst.congr_of_eventuallyEq (fixed_base_near h h' hp hp'))
    have hv : (P (D (P.symm t))).1 = (P (P.symm t)).1 :=
      congrArg (fun T ↦ T (P.symm t)) he
    rw [P.apply_symm_apply] at hv
    exact hv
  · intro v
    let c := chartAt V(m) y y
    let incl := (0 : V(d) →L[ℂ] V(m)).prod (ContinuousLinearMap.id ℂ V(d))
    have hi : HasFDerivAt (fun t ↦ (c,t)) incl (u p) :=
      (hasFDerivAt_const c (u p)).prodMk (hasFDerivAt_id _)
    have hJ := P.symm.hasFDerivAt.comp (u p) hi
    have hq : P.symm (c,u p) = z p.val := by
      rw [← fiber_slice_value h hp, P.symm_apply_apply]
    have he := fiber_slice_transition h h' (u.map_source hp) (by rwa [u.left_inv hp])
    rw [← hq] at hc
    have hd := ((hc.comp (u p) hJ).snd.congr_of_eventuallyEq he).fderiv
    exact congrArg (fun T ↦ T v) hd.symm

end KAWA
