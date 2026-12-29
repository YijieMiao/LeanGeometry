module

public import CTLogSmooth
public import MScalarRigidity
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Strict local contact with zero Levi matrix

The square of the sum of squared coordinate distances has a strict minimum
and a vanishing real Hessian at the center. Extending its germ gives a
global smooth function with exactly the same local behavior.
-/

public section
noncomputable section
namespace KAWA.Yau
open KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold

private theorem hessian_square {q : V → ℝ} {a : V} (hq : ContDiff ℝ ∞ q)
    (hz : q a = 0) (hm : IsLocalMin q a) :
    fderiv ℝ (fderiv ℝ (fun z ↦ q z ^ 2)) a = 0 := by
  have hd := hq.differentiable (by simp)
  have hh : DifferentiableAt ℝ (fderiv ℝ q) a :=
    (hq.fderiv_right (m := ∞) (by simp)).differentiable (by simp) a
  have he : fderiv ℝ (fun z ↦ q z ^ 2) = fun z ↦ (2 * q z) • fderiv ℝ q z := by
    funext z
    rw [fderiv_fun_pow 2 (hd z)]
    simp [nsmul_eq_mul]
  have h2 : DifferentiableAt ℝ (fun z ↦ 2 * q z) a := (hd a).const_mul 2
  rw [he, fderiv_fun_smul h2 hh]
  simp [hz, hm.fderiv_eq_zero]

private theorem flat_coordinates (a : V) :
    ∃ F : V → ℝ, ContDiff ℝ ∞ F ∧ F a = 0 ∧ (∀ z, z ≠ a → 0 < F z) ∧
      fderiv ℝ (fderiv ℝ F) a = 0 := by
  let q (z : V) := ∑ i, ‖z i - a i‖ ^ 2
  have hq : ContDiff ℝ ∞ q := by
    refine ContDiff.sum (s := Finset.univ) (f := fun i (z : V) ↦ ‖z i - a i‖ ^ 2) ?_
    intro i _
    have h : ContDiff ℝ ∞ (fun z : V ↦ z i - a i) := by fun_prop
    exact h.norm_sq ℝ
  have hz : q a = 0 := by simp [q]
  have hm : IsLocalMin q a := by
    apply Eventually.of_forall
    intro z
    change q a ≤ q z
    rw [hz]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine ⟨fun z ↦ q z ^ 2, hq.pow 2, by simp [hz], ?_, hessian_square hq hz hm⟩
  intro z h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have hp : 0 < q z :=
    Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i,
      pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hi)) 2⟩
  exact pow_pos hp 2

/-- A smooth strict local minimum can be chosen to leave the Levi matrix at
the point unchanged when added to a test function. -/
theorem flat_minimum (x : X) :
    ∃ g : FunR, g x = 0 ∧ (∀ᶠ y in 𝓝[≠] x, 0 < g y) ∧
      metricMatrix (ddC n X g) (achart V x) (chartAt V x x) = 0 := by
  let : IsManifold 𝓘(ℝ,V) ∞ X := real_smooth_manifold
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source V x
  have hz := e.val.map_source hx
  obtain ⟨F, hF, h0, hp, hh⟩ := flat_coordinates (e.val x)
  have hc : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ e.val e.val.source := contMDiffOn_chart
  have hg : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (F ∘ e.val) y := by
    filter_upwards [e.val.open_source.mem_nhds hx] with y hy
    exact (hF.contMDiff (e.val y)).comp y (hc.contMDiffAt (e.val.open_source.mem_nhds hy))
  obtain ⟨g, he⟩ := CT.extend_smooth_germ hg
  refine ⟨g, he.self_of_nhds.trans h0, ?_, ?_⟩
  · filter_upwards [he.filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (e.val.open_source.mem_nhds hx),
      self_mem_nhdsWithin] with y hy hy' hne
    rw [hy]
    exact hp _ (fun h ↦ hne (e.val.injOn hy' hx h))
  · have hs := (e.val.continuousAt_symm hz).tendsto
    rw [e.val.left_inv hx] at hs
    have heq : g ∘ e.val.symm =ᶠ[𝓝 (e.val x)] F := by
      filter_upwards [hs.eventually he, e.val.open_target.mem_nhds hz] with z hez hz'
      exact hez.trans (congrArg F (e.val.right_inv hz'))
    change metricMatrix (ddC n X g) e (e.val x) = 0
    rw [metricMatrix_ddC g e hz, (heq.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ), hh]
    ext i j
    simp [leviMatrix, leviValue]
    rfl

end KAWA.Yau
