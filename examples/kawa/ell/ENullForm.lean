module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Integration by parts for first derivatives in two constant directions -/

public section
noncomputable section
namespace KAWA.Elliptic
open MeasureTheory Filter Set
open scoped Convolution ContDiff Manifold Topology
set_option maxHeartbeats 1600000

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
variable {U : Set (EuclideanSpace ℝ (Fin m))} {f g : EuclideanSpace ℝ (Fin m) → ℝ}

-- Each factor contributes just its first derivative to the Hessian.
private theorem convolution_swap (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hf' : HasCompactSupport f) (hg' : HasCompactSupport g) (a b : E) :
    (∫ x, fderiv ℝ f x a * fderiv ℝ g (-x) b) =
      ∫ x, fderiv ℝ f x b * fderiv ℝ g (-x) a := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let A := L.precompL E
  let B := A.precompR E
  let H := (fderiv ℝ f ⋆[B, volume] fderiv ℝ g) 0
  have h₁ := hf'.hasFDerivAt_convolution_left L hf (hg.continuous.locallyIntegrable (μ := volume))
  have hdf : LocallyIntegrable (fderiv ℝ f) volume :=
    (hf.continuous_fderiv one_ne_zero).locallyIntegrable
  have h₂ := hg'.hasFDerivAt_convolution_right A hdf hg 0
  have hsym : H b a = H a b := second_derivative_symmetric h₁ h₂ b a
  have hi : Integrable (fun x ↦ B (fderiv ℝ f x) (fderiv ℝ g (0 - x))) volume :=
    (hg'.fderiv ℝ).convolutionExists_right B hdf (hg.continuous_fderiv one_ne_zero) 0
  have he (v w : E) : H v w = ∫ x, fderiv ℝ f x w * fderiv ℝ g (-x) v := by
    unfold H
    rw [convolution_def, ContinuousLinearMap.integral_apply hi,
      ContinuousLinearMap.integral_apply (hi.apply_continuousLinearMap v)]
    simp only [zero_sub]
    rfl
  exact (he b a).symm.trans (hsym.trans (he a b))

private theorem global_swap (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hf' : HasCompactSupport f) (hg' : HasCompactSupport g) (a b : E) :
    (∫ x, fderiv ℝ f x a * fderiv ℝ g x b) =
      ∫ x, fderiv ℝ f x b * fderiv ℝ g x a := by
  let h : E → ℝ := fun x ↦ g (-x)
  have hc : ContDiff ℝ 1 h := hg.comp contDiff_id.neg
  have hsup : HasCompactSupport h := hg'.comp_homeomorph (Homeomorph.neg E)
  have hd (x v : E) : fderiv ℝ h (-x) v = -fderiv ℝ g x v := by
    have hh : HasFDerivAt h ((fderiv ℝ g (- -x)).comp (-ContinuousLinearMap.id ℝ E)) (-x) :=
      ((hg.differentiable one_ne_zero) (- -x)).hasFDerivAt.comp (-x)
        (hasFDerivAt_id (-x)).neg
    rw [hh.fderiv, neg_neg, ContinuousLinearMap.comp_apply,
      _root_.neg_apply, ContinuousLinearMap.id_apply, map_neg]
  have he := convolution_swap hf hc hf' hsup a b
  simp only [hd, mul_neg, integral_neg, neg_inj] at he
  exact he

private theorem cutoff (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ U) :
    ∃ h : E → ℝ, ContDiff ℝ 1 h ∧ HasCompactSupport h ∧
      ∀ x ∈ tsupport g, fderiv ℝ f x = fderiv ℝ h x := by
  obtain ⟨W,hW,hgW,hWU,hcomp⟩ :=
    exists_open_between_and_isCompact_closure hc.isCompact ho hs
  obtain ⟨χ,hχ,hzero,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := 1) 𝓘(ℝ,E) hc.isCompact.isClosed (t := W) (by rwa [hW.interior_eq])
  have hsm : ContDiff ℝ 1 χ := contMDiff_iff_contDiff.mp χ.contMDiff
  refine ⟨fun x ↦ χ x * f x, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ closure W
    · exact hsm.contDiffAt.mul (hf.contDiffAt (ho.mem_nhds (hWU hx)))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hx] with y hy
    rw [hzero y (fun h ↦ hy (subset_closure h)), zero_mul]
  · apply HasCompactSupport.of_support_subset_isCompact hcomp
    intro x hx
    by_contra h
    exact hx (by simp only [hzero x (fun h' ↦ h (subset_closure h')), zero_mul])
  intro x hx
  have he : f =ᶠ[𝓝 x] (fun y ↦ χ y * f y) := by
    filter_upwards [hχ.filter_mono (nhds_le_nhdsSet hx)] with y hy
    rw [hy,one_mul]
  exact he.fderiv_eq

/-- Interchanging two constant directions in the integral of first
derivatives requires only C¹ regularity. The second factor is compactly
supported in the open set on which the first is C¹. -/
theorem integral_fderiv_mul_swap (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ U) (a b : E) :
    (∫ x in U, fderiv ℝ f x a * fderiv ℝ g x b) =
      ∫ x in U, fderiv ℝ f x b * fderiv ℝ g x a := by
  obtain ⟨h,hh,hc',he⟩ := cutoff ho hf hc hs
  have hi (v w : E) : (∫ x in U, fderiv ℝ f x v * fderiv ℝ g x w) =
      ∫ x, fderiv ℝ h x v * fderiv ℝ g x w := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ tsupport g
      · rw [he x hx]
      rw [fderiv_of_notMem_tsupport ℝ hx, _root_.zero_apply, mul_zero, mul_zero]
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (mt (@hs x) hx), _root_.zero_apply, mul_zero]
  exact (hi a b).trans ((global_swap hh hg hc' hc a b).trans (hi b a).symm)

end KAWA.Elliptic
