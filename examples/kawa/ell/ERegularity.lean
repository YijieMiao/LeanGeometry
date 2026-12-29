module

public import EHessianChart
public import ELeviSymbol
public import ELogEquation

/-! # Smoothness for the complex Monge–Ampère equation -/

public section
noncomputable section
namespace KAWA.Elliptic
open KAWA.Yau
open KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 4500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

open LeanGeometry IsManifold
open scoped Matrix.Norms.Elementwise

/-- A positive C² solution of the logarithmic determinant equation with
a smooth right side and locally Hölder real Hessian is smooth. -/
theorem kahler_regular [NeZero n] (q : ↥(closedForms n X)) (hq : IsKahler q)
    (F : FunR) (u : X → ℝ)
    (hs : ∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z)
    (hh : LocallyHolderHessian n (1/2) u)
    (he : ∀ j : Chart n X, ∀ z ∈ j.val.target,
      (metricMatrix q j z + chartLevi u j z).PosDef ∧
      Real.log ((metricMatrix q j z + chartLevi u j z).det.re /
        (metricMatrix q j z).det.re) = F (j.val.symm z)) :
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ u := by
  let : IsManifold 𝓘(ℝ,V) ∞ X := real_smooth_manifold
  intro x
  obtain ⟨j,m,L,U,hx,hm,ho,hc,hU,hH⟩ := hessian_chart u hh x
  let c := L.symm (j.val x)
  let w := u ∘ j.val.symm
  let f := w ∘ L
  let A := metricMatrix q j ∘ L
  let g := fun z ↦ F (j.val.symm (L z)) + Real.log (A z).det.re
  have hf : ContDiffOn ℝ 2 f U :=
    fun z hz ↦ ((hs j _ (hU hz)).comp z L.contDiff.contDiffAt).contDiffWithinAt
  have hA (z) (hz : z ∈ U) : ContDiffAt ℝ ∞ A z :=
    (metricMatrix_smooth q j (hU hz)).comp z L.contDiff.contDiffAt
  have hp (z) (hz : z ∈ U) : 0 < (A z).det.re :=
    (Complex.pos_iff.mp (metricMatrix_posDef hq j (hU hz)).det_pos).1
  have hg : ContDiffOn ℝ ∞ g U := by
    intro z hz
    have h₁ := (smooth_in_chart F j (hU hz)).comp z L.contDiff.contDiffAt
    have h₂ := (smooth_log_matrix (hp z hz).ne').comp z (hA z hz)
    exact (h₁.add h₂).contDiffWithinAt
  have hL (z) : realLevi L (fderiv ℝ (fderiv ℝ f) z) = chartLevi u j (L z) :=
    realLevi_comp L w z
  have hpos (z) (hz : z ∈ U) :
      (A z + realLevi L (fderiv ℝ (fderiv ℝ f) z)).PosDef := by
    rw [hL]
    exact (he j _ (hU hz)).1
  have hlog (z) (hz : z ∈ U) :
      Real.log (A z + realLevi L (fderiv ℝ (fderiv ℝ f) z)).det.re = g z := by
    have hne := (Complex.pos_iff.mp (hpos z hz).det_pos).1.ne'
    rw [hL] at hne ⊢
    exact sub_eq_iff_eq_add.mp ((Real.log_div hne (hp z hz).ne').symm.trans (he j _ (hU hz)).2)
  have ht : ContDiffAt ℝ ∞ f c := log_equation_regular hm
    (show 0 < (1/2 : ℝ) by norm_num) (by norm_num) ho f hf hH c hc A (realLevi L) g
    (fun z hz ↦ (hA z hz).contDiffWithinAt) hg hlog (hpos c hc)
    (complexHeatMatrix_posDef L (hpos c hc)) (realLevi_trace L _)
  have heq : f ∘ L.symm = w := funext fun z ↦ congrArg w (L.apply_symm_apply z)
  have hs' : ContDiffAt ℝ ∞ w (j.val x) := by
    rw [← heq]
    exact ht.comp _ L.symm.contDiff.contDiffAt
  have hj := subset_maximalAtlas (I := 𝓘(ℝ,V)) (n := ∞) j.property
  apply ((contMDiffAt_iff_contDiffAt.mpr hs').comp x
    (contMDiffAt_of_mem_maximalAtlas hj hx)).congr_of_eventuallyEq
  exact (j.val.open_source.eventually_mem hx).mono fun y hy ↦ congrArg u (j.val.left_inv hy).symm

end KAWA.Elliptic
