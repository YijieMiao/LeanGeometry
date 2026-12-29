module

public import LeanGeometry.Geometry.Complex.AnalyticOperations
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Proper analytic subsets have dense complement

KAWA §2.4 uses complex differentiability on open sets to define the local
equations. Restriction to affine complex lines in a ball is enough to
propagate their vanishing, with no stronger assumption on the equations.
-/

public section
noncomputable section
namespace KAWA.CT
open Set Filter Metric
open scoped ContDiff Topology Manifold

/-- A one-variable identity theorem on each affine complex line. -/
theorem eqOn_zero_of_differentiableOn_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {B : Set E} (ho : IsOpen B) (hc : Convex ℝ B)
    {F : E → ℂ} (hF : DifferentiableOn ℂ F B) {z : E} (hz : z ∈ B)
    (he : F =ᶠ[𝓝 z] 0) : EqOn F 0 B := by
  intro y hy
  let L : ℂ → E := fun t ↦ z + t • (y - z)
  have h0 : L 0 = z := by simp only [L, zero_smul, add_zero]
  have h1 : L 1 = y := by simp only [L, one_smul, add_sub_cancel]
  have hL : Differentiable ℂ L := fun _ ↦
    (differentiableAt_id.smul_const (y - z)).const_add z
  have hc' : Convex ℝ (L ⁻¹' B) := by
    intro u hu v hv a b ha hb hab
    have hlin : L (a • u + b • v) = a • L u + b • L v := by
      simp only [L, smul_add, add_smul, smul_assoc]
      rw [add_add_add_comm, ← add_smul, hab, one_smul]
    exact show L (a • u + b • v) ∈ B by rw [hlin]; exact hc hu hv ha hb hab
  have hA := (hF.comp hL.differentiableOn (mapsTo_preimage L B)).analyticOnNhd
    (ho.preimage hL.continuous)
  have he' : F ∘ L =ᶠ[𝓝 0] 0 :=
    (hL.continuous.tendsto' 0 z h0).eventually he
  have h := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc'.isPreconnected
    (show (0 : ℂ) ∈ L ⁻¹' B by rwa [mem_preimage, h0]) he'
    (show (1 : ℂ) ∈ L ⁻¹' B by rwa [mem_preimage, h1])
  rw [Function.comp_apply, h1] at h
  exact h

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] {A : Set X}
local notation "V" => (Fin n → ℂ)
local notation "J" => 𝓘(ℂ,V)

/-- The differentiability assertion and all equations hold on one neighborhood. -/
theorem analytic_equations (h : IsAnalyticSubvariety V A) (x : X) :
    ∃ (N : ℕ) (_ : 0 < N) (f : Fin N → X → ℂ),
      ∀ᶠ y in 𝓝 x, (∀ i, MDifferentiableAt J 𝓘(ℂ,ℂ) (f i) y) ∧
        (y ∈ A ↔ ∀ i, f i y = 0) := by
  obtain ⟨U, ho, hx, N, hN, f, hf, he⟩ := h.local_equations x
  refine ⟨N, hN, f, ?_⟩
  filter_upwards [ho.eventually_mem hx] with y hy
  exact ⟨fun i ↦ (hf i).mdifferentiableAt (ho.mem_nhds hy), he y hy⟩

/-- Any analytic set's interior is a union of connected components. -/
theorem isClosed_interior_analytic (h : IsAnalyticSubvariety V A) :
    IsClosed (interior A) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨U, ho, hxU, N, _, f, hf, he⟩ := h.local_equations x
  let e := chartAt V x
  have hx' : x ∈ e.source := mem_chart_source _ _
  have hz := e.map_source hx'
  have hU : e.symm (e x) ∈ U := by rwa [e.left_inv hx']
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds hz)
      ((e.continuousAt_symm hz).preimage_mem_nhds (ho.mem_nhds hU)))
  let B := ball (e x) r
  have hn : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ e y ∈ B :=
    (e.open_source.eventually_mem hx').and ((e.continuousAt hx').tendsto.eventually
      (isOpen_ball.eventually_mem (mem_ball_self hr)))
  obtain ⟨y, ⟨hys, hyb⟩, hy⟩ := mem_closure_iff_nhds.mp hx _ hn
  have hzero (i : Fin N) : EqOn (f i ∘ e.symm) 0 B := by
    have hs : MDifferentiableOn J J e.symm B :=
      (mdifferentiable_chart (I := J) x).2.mono (fun _ hb ↦ (hB hb).1)
    have ht := (e.continuousAt_symm (e.map_source hys)).tendsto
    rw [e.left_inv hys] at ht
    refine eqOn_zero_of_differentiableOn_convex isOpen_ball (convex_ball _ _)
      ((hf i).comp hs (fun _ hb ↦ (hB hb).2)).differentiableOn hyb ?_
    filter_upwards [isOpen_ball.eventually_mem hyb,
      ht.eventually (isOpen_interior.eventually_mem hy)] with t ht' hta
    exact (he _ (hB ht').2).mp (interior_subset hta) i
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hn] with z hz'
  have hza := (he _ (hB hz'.2).2).mpr fun i ↦ hzero i hz'.2
  rwa [e.left_inv hz'.1] at hza

theorem interior_eq_empty_of_analytic [PreconnectedSpace X]
    (h : IsAnalyticSubvariety V A) (hp : A ≠ univ) : interior A = ∅ := by
  have hc : IsClopen (interior A) := ⟨isClosed_interior_analytic h, isOpen_interior⟩
  exact (isClopen_iff.mp hc).resolve_right fun h' ↦
    hp (eq_univ_of_univ_subset (h' ▸ (interior_subset : interior A ⊆ A)))

theorem dense_compl_analytic [PreconnectedSpace X]
    (h : IsAnalyticSubvariety V A) (hp : A ≠ univ) : Dense Aᶜ :=
  interior_eq_empty_iff_dense_compl.mp (interior_eq_empty_of_analytic h hp)

end KAWA.CT
