module

public import IntrinsicOrder
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Levi-Civita coefficients and real two-tensors

The real metric is an ordinary smooth field of bilinear forms on a
coordinate domain. The connection is computed from its first derivative
by the Koszul formula. Positivity gives invertibility at every point of
the domain, including in dimension zero.
-/

public section
noncomputable section
namespace KAWA.RealChart
open Filter Set
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U K : Set E} {g : E → E →L[ℝ] E →L[ℝ] ℝ}
local notation "D" => (E →L[ℝ] ℝ)
local notation "B" => (E →L[ℝ] D)

/-- A positive real bilinear pairing identifies the space with its dual. -/
theorem positive_invertible [FiniteDimensional ℝ E]
    {b : B} (hp : ∀ v ≠ 0, 0 < b v v) : b.IsInvertible := by
  have hi : Function.Injective b := by
    intro x y h
    by_contra hn
    have hxy := hp (x-y) (sub_ne_zero.mpr hn)
    rw [map_sub b,h,sub_self] at hxy
    exact lt_irrefl _ hxy
  have hdim : Module.finrank ℝ E = Module.finrank ℝ D := by
    let e : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] D := LinearMap.toContinuousLinearMap
    exact (Module.finrank_linearMap_self _ _ _).symm.trans e.finrank_eq
  have hs : Function.Surjective b :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective b (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),rfl⟩


/-- Levi-Civita Christoffel symbols in affine coordinates, obtained by
raising the final index of the first-kind Christoffel symbols.
The metric is inverted on the open positive-definite locus. -/
@[expose] def christoffel (g : E → B) (x : E) : E →L[ℝ] E →L[ℝ] E :=
  let A := fderiv ℝ g x
  let C := (2 : ℝ)⁻¹ • (A + A.flip - ((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap).comp A.flip)
  (ContinuousLinearMap.compL ℝ E D E (g x).inverse).comp C

variable [FiniteDimensional ℝ E]

/-- Koszul formula with the bracket terms zero for constant coordinate
vector fields. -/
theorem christoffel_pairing {x : E} (hp : ∀ v ≠ 0, 0 < g x v v) (u v w : E) :
    g x (christoffel g x u v) w =
      (fderiv ℝ g x u v w + fderiv ℝ g x v u w - fderiv ℝ g x w u v) / 2 := by
  let A := fderiv ℝ g x
  let C := (2 : ℝ)⁻¹ • (A + A.flip - ((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap).comp A.flip)
  have he : g x ((g x).inverse (C u v)) = C u v :=
    ((positive_invertible hp).inverse_apply_eq.mp rfl).symm
  change g x ((g x).inverse (C u v)) w = _
  rw [he]
  change (2 : ℝ)⁻¹ * (A u v w + A v u w - A w u v) = _
  rw [div_eq_mul_inv,mul_comm]

/-- All derivatives of the fixed background coefficients exist on the
open set. -/
theorem contDiffOn_christoffel (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < g x v v) :
    ContDiffOn ℝ ∞ (christoffel g) U := by
  let := FiniteDimensional.completeSpace ℝ E
  have hi : ContDiffOn ℝ ∞ (fun x ↦ (g x).inverse) U := by
    intro x hx
    exact ((positive_invertible (hp x hx)).contDiffAt_map_inverse.comp x
      (hg.contDiffAt (ho.mem_nhds hx))).contDiffWithinAt
  have hd := hg.fderiv_of_isOpen ho (m := ∞) (by simp)
  have ht := (ContinuousLinearMap.flipₗᵢ ℝ E E D).contDiff.comp_contDiffOn hd
  have hc := contDiffOn_const (c := (2 : ℝ)⁻¹) |>.smul
    ((hd.add ht).sub ((contDiffOn_const (c := ((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap))).clm_comp ht))
  exact ((ContinuousLinearMap.compL ℝ E D E).contDiff.comp_contDiffOn hi).clm_comp hc


omit [FiniteDimensional ℝ E] in
private theorem metric_deriv_symm (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (h : ∀ x ∈ U, ∀ v w, g x v w = g x w v) {x : E} (hx : x ∈ U) (u v w : E) :
    fderiv ℝ g x u v w = fderiv ℝ g x u w v := by
  have he : ((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap) ∘ g =ᶠ[𝓝 x] g := by
    filter_upwards [ho.mem_nhds hx] with y hy
    ext a b
    exact h y hy b a
  have hd := (((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp x
    ((hg.differentiableOn (by simp) x hx).differentiableAt (ho.mem_nhds hx)).hasFDerivAt).fderiv
  rw [he.fderiv_eq] at hd
  exact congrArg (fun L : E →L[ℝ] B ↦ L u v w) hd

/-- Vanishing of the torsion of the computed connection. -/
theorem christoffel_symm (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (h : ∀ x ∈ U, ∀ v w, g x v w = g x w v)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < g x v v) {x : E} (hx : x ∈ U) (u v : E) :
    christoffel g x u v = christoffel g x v u := by
  have he : g x (christoffel g x u v) = g x (christoffel g x v u) := by
    ext w
    rw [christoffel_pairing (hp x hx),christoffel_pairing (hp x hx),
      metric_deriv_symm ho hg h hx w u v,add_comm]
  obtain ⟨L,hL⟩ := positive_invertible (hp x hx)
  apply L.injective
  rwa [← ContinuousLinearEquiv.coe_coe,hL]

/-- Metric compatibility. The two terms on the right correspond to the
two slots of the real background metric. -/
theorem christoffel_metric (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (h : ∀ x ∈ U, ∀ v w, g x v w = g x w v)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < g x v v) {x : E} (hx : x ∈ U) (u v w : E) :
    fderiv ℝ g x u v w =
      g x (christoffel g x u v) w + g x v (christoffel g x u w) := by
  rw [h x hx v,christoffel_pairing (hp x hx),christoffel_pairing (hp x hx),
    metric_deriv_symm ho hg h hx u w v]
  ring

end KAWA.RealChart
