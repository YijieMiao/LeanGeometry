module

public import DifferentialGeometry.Analysis.Schauder.Elliptic.LegendreSystemHigherRegularity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Ring

/-! # Augmenting the gradient by a quadratic coordinate function

The graph of the gradient has a first derivative with exactly the
oscillation of the original Hessian. A smooth change of dependent
variables removes the Hessian at the center and supplies the position
as the derivative of the additional scalar component. -/

public section
noncomputable section
namespace KAWA.Elliptic
open Set Filter MeasureTheory DifferentialGeometry.Analysis.Schauder
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 5

variable {n l : ℕ} {α ε lam : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "W" => EuclideanSpace ℝ (Fin l)
local notation "P" => (E →L[ℝ] W)
variable {U : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
  {Ψ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin l)) → ℝ}

local notation "D₁" => (E →L[ℝ] ℝ)

private theorem graph_holder (ho : IsOpen U) (f : E → ℝ) (hf : ContDiffOn ℝ 2 f U)
    (hh : ∃ C : ℝ, ∀ x ∈ U, ∀ y ∈ U,
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ C * ‖x-y‖ ^ α) :
    isLocallyHolderCkAlpha 1 α (fun x ↦ (x, fderiv ℝ f x)) U := by
  let G (x : E) := (x, fderiv ℝ f x)
  let H := fderiv ℝ (fderiv ℝ f)
  have hD : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen ho (by norm_num)
  have hG : ContDiffOn ℝ 1 G U := contDiffOn_id.prodMk hD
  have he (x : E) (hx : x ∈ U) :
      fderiv ℝ G x = (ContinuousLinearMap.id ℝ E).prod (H x) :=
    ((hasFDerivAt_id x).prodMk
      (((hD.contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt)).fderiv
  refine (isLocallyHolderCk_succ_iff_fderiv n (E × D₁) 0 α G U ho).1.mpr
    ⟨hG, hG.fderiv_of_isOpen ho (by simp), ?_⟩
  obtain ⟨C,hC⟩ := hh
  intro K _ hK
  refine ⟨C,fun x hx y hy ↦ ?_⟩
  have hd : fderiv ℝ G x - fderiv ℝ G y = (0 : E →L[ℝ] E).prod (H x - H y) := by
    rw [he x (hK hx),he y (hK hy)]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp
  rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map, hd, ContinuousLinearMap.opNorm_prod, Prod.norm_def,
    norm_zero, max_eq_right (norm_nonneg _)]
  exact hC x (hK hx) y (hK hy)

/-- Centering the gradient permits local regularity of the original
scalar solution to be recovered from the augmented vector field. -/
theorem augment_gradient (ho : IsOpen U) (ha : 0 < α) (hb : α < 1) (c : E)
    (R : W ≃L[ℝ] (D₁ × ℝ)) (f : E → ℝ) (hf : ContDiffOn ℝ 2 f U)
    (hh : ∃ C : ℝ, ∀ x ∈ U, ∀ y ∈ U,
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ C * ‖x-y‖ ^ α) :
    ∃ u : E → W, isLocallyHolderCkAlpha 1 α u U ∧
      (∀ x ∈ U, ∀ v, R (fderiv ℝ u x v) =
        ((fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) c) v, ⟪x-c,v⟫_ℝ)) ∧
      (∀ V : Set E, V ⊆ U → IsOpen V → ContDiffOn ℝ ∞ u V → ContDiffOn ℝ ∞ f V) := by
  let H := fderiv ℝ (fderiv ℝ f) c
  let G (x : E) := (x, fderiv ℝ f x)
  let L (p : E × D₁) := R.symm (p.2 - H (p.1-c), ‖p.1-c‖ ^ 2 * (2 : ℝ)⁻¹)
  have hL : ContDiff ℝ ∞ L := by
    have hd : ContDiff ℝ ∞ (fun p : E × D₁ ↦ p.1 - c) := contDiff_fst.sub contDiff_const
    exact R.symm.contDiff.comp ((contDiff_snd.sub (H.contDiff.comp hd)).prodMk
      ((hd.norm_sq ℝ).mul contDiff_const))
  have hG := graph_holder ho f hf hh
  refine ⟨L ∘ G, ?_, ?_, ?_⟩
  · exact isLocallyHolderCk_comp E (E × D₁) W 1 α G L U univ ha hb.le ho isOpen_univ
      (mapsTo_univ _ _) (Or.inl le_rfl) hG.1 hG.2 (hL.of_le (by simp)).contDiffOn
      (isLocallyHolderCk_of_contDiffOn_succ _ _ 1 α _ univ ha hb.le isOpen_univ
        (hL.of_le (by simp)).contDiffOn)
  · intro x hx v
    have hd := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const c
    have hD : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen ho (by norm_num)
    have hdf := ((hD.contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    have dh := R.symm.hasFDerivAt.comp x
      ((hdf.sub (H.hasFDerivAt.comp x hd)).prodMk (hd.norm_sq.mul_const (2 : ℝ)⁻¹))
    refine (congrArg (fun A : P ↦ R (A v)) dh.fderiv).trans ?_
    simp [H, two_smul, inner_sub_left]
    ring
  · intro V hV hvo hu
    apply (contDiffOn_infty_iff_fderiv_of_isOpen hvo).mpr
    refine ⟨(hf.differentiableOn (by norm_num)).mono hV,?_⟩
    have hr : ContDiffOn ℝ ∞ (R ∘ (L ∘ G)) V := R.contDiff.comp_contDiffOn hu
    have hh' : ContDiff ℝ ∞ (fun x : E ↦ H (x-c)) :=
      H.contDiff.comp (contDiff_id.sub contDiff_const)
    apply (hr.fst.add hh'.contDiffOn).congr
    intro x _
    simp [G,L]

end KAWA.Elliptic
