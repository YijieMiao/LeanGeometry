module

public import LeanWorkspace.KAWA.CurvatureNorm
public import LeanWorkspace.KAWA.TraceContraction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Reality of the bisectional curvature in KAWA §2.2 -/

public section
namespace KAWA
open Matrix Complex
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "M(" m ")" => Matrix (Fin m) (Fin m) ℂ
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ}

open scoped ComplexOrder MatrixOrder
variable {χ : ↥(closedForms n X)} {ε S : ℝ} {u : X → ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯

private theorem adjoint_mixed {f : V(n) → M(n)} {z : V(n)} (hf : DifferentiableAt ℝ f z) (v : V(n)) :
    (wirtingerBar f z v)ᴴ = wirtinger (fun y ↦ (f y)ᴴ) z v := by
  let L : M(n) →L[ℝ] M(n) := (starL ℝ).toContinuousLinearMap
  have h := (L.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ (f y)ᴴ) z = _ at h
  erw [wirtingerBar,wirtinger,h,conjTranspose_smul,conjTranspose_add,conjTranspose_smul,
    star_inv₀,star_ofNat,Complex.star_def,Complex.conj_I,neg_smul,← sub_eq_add_neg]
  rfl

theorem loweredCurvature_adjoint (hw : IsKahler b) (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) (k l : Fin n) :
    (loweredCurvature b e z k l)ᴴ = loweredCurvature b e z l k := by
  let u := (Pi.single k 1 : V(n))
  let v := (Pi.single l 1 : V(n))
  let f := metricMatrix b e
  have hd := differentiableAt_wirtinger ((metricMatrix_smooth b e hz).of_le (m := 2) (by simp)) u
  have hmix : (wirtingerBar (fun y ↦ wirtinger f y u) z v)ᴴ =
      wirtingerBar (fun y ↦ wirtinger f y v) z u := by
    rw [adjoint_mixed hd]
    ext j i : 1
    have he : (fun y ↦ (wirtinger f y u)ᴴ j i) =ᶠ[𝓝 z]
        (fun y ↦ wirtingerBar (fun p ↦ f p j i) y u) := by
      filter_upwards [e.val.open_target.eventually_mem hz] with y hy
      rw [wirtingerBar_apply ((metricMatrix_smooth b e hy).differentiableAt (by simp)),
        metricMatrix_wirtingerBar b e hy]
    have ha : DifferentiableAt ℝ (fun y ↦ (wirtinger f y u)ᴴ) z :=
      (show M(n) →L[ℝ] M(n) from (starL ℝ).toContinuousLinearMap).differentiableAt.comp z hd
    rw [← wirtinger_apply ha, metricMatrix_mixed_entry b e hz]
    exact congrArg (fun T : V(n) →L[ℝ] ℂ ↦ (2 : ℂ)⁻¹ • (T v - I • T (I • v))) (he.fderiv_eq (𝕜 := ℝ))
  unfold f u v at hmix
  rw [loweredCurvature_product hw e hz,loweredCurvature_product hw e hz,conjTranspose_add,
    conjTranspose_neg,hmix,metricMatrix_wirtingerBar b e hz,metricMatrix_wirtingerBar b e hz,
    chernSymbol,chernSymbol,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    (metricMatrix_posDef hw e hz).inv.isHermitian.eq,Matrix.mul_assoc]

theorem curvatureComponents_hermitian (hw : IsKahler b) (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) :
    (curvatureComponents b e z).IsHermitian := by
  apply Matrix.ext
  intro jl ik
  exact congrArg (fun A ↦ A jl.1 ik.1) (loweredCurvature_adjoint hw e hz jl.2 ik.2)

/-- No normalization of the two directions is imposed. -/
@[expose] noncomputable def bisectionalCurvature (b : ↥(closedForms n X)) (e : Chart n X)
    (z ξ η : V(n)) : ℝ :=
  let v := fun ik : Fin n × Fin n ↦ ξ ik.1 * η ik.2
  (star v ⬝ᵥ curvatureComponents b e z *ᵥ v).re

theorem bisectionalCurvature_apply (hw : IsKahler b) (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) (ξ η : V(n)) :
    (bisectionalCurvature b e z ξ η : ℂ) =
      ∑ j, ∑ l, ∑ i, ∑ k, loweredCurvature b e z k l j i * ξ i * star (ξ j) * η k * star (η l) := by
  let v := fun ik : Fin n × Fin n ↦ ξ ik.1 * η ik.2
  let c := star v ⬝ᵥ curvatureComponents b e z *ᵥ v
  have hc : star c = c := (curvatureComponents_hermitian hw e hz).star_dotProduct_mulVec_comm v v
  have hr : (c.re : ℂ) = c := by
    have hi := congrArg Complex.im hc
    rw [Complex.star_def,conj_im] at hi
    apply Complex.ext
    · rfl
    · rw [ofReal_im]; linarith
  refine hr.trans ?_
  simp only [c,v,dotProduct,mulVec,curvatureComponents,of_apply,Pi.star_apply,star_mul,
    Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end KAWA
