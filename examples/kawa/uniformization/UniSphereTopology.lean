import RiemannDynamics.Uniformization.Perron.PathCover
import RiemannDynamics.Uniformization.SphereManifold
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homotopy.Lifting

/-! # Simple connectedness of the Riemann sphere

Lift its two affine parametrizations through a covering with common value
over one. Uniqueness on the punctured plane glues the lifts. Applying the
result to the path cover identifies the sphere with a simply connected
space. The charts and path cover are from Will (Ziang) Li's RiemannDynamics.
-/

noncomputable section
namespace KAWA.Uni

open Set Filter RiemannDynamics
open scoped Topology
local notation "P" => OnePoint ℂ
local notation "pt" => ((1 : ℂ) : OnePoint ℂ)
set_option maxHeartbeats 900000
set_option maxSynthPendingDepth 8

variable {Y : Type*} [TopologicalSpace Y]

private theorem inversion_eval (z : ℂ) (hz : z ≠ 0) :
    inversionHomeomorph ((z⁻¹ : ℂ) : P) = (z : P) := by
  rw [inversionHomeomorph_apply,inversionGL_smul_coe,ite_eq_right (inv_ne_zero hz),inv_inv]

/-- A section through any prescribed point in the fiber over one. -/
theorem sphere_cover_section {p : Y → P} (hp : IsCoveringMap p) (y : Y) (hy : p y = pt) :
    ∃ s : C(P,Y), s pt = y ∧ Function.RightInverse s p := by
  classical
  let u : C(ℂ,P) := ⟨fun z ↦ (z : P),OnePoint.continuous_coe⟩
  let v : C(ℂ,P) := ⟨fun z ↦ inversionHomeomorph (z : P),
    inversionHomeomorph.continuous.comp OnePoint.continuous_coe⟩
  have hv : p y = v 1 := hy.trans (by simpa [v] using (inversion_eval 1 one_ne_zero).symm)
  obtain ⟨f,⟨hf,hf'⟩,_⟩ := hp.existsUnique_continuousMap_lifts u 1 y hy
  obtain ⟨g,⟨hg,hg'⟩,_⟩ := hp.existsUnique_continuousMap_lifts v 1 y hv
  have hc : IsPreconnected ({0}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)).isPreconnected
  have he : EqOn f (g ∘ fun z : ℂ ↦ z⁻¹) ({0}ᶜ : Set ℂ) := by
    refine hp.eqOn_of_comp_eqOn hc f.continuous.continuousOn
      (g.continuous.comp_continuousOn (continuousOn_id.inv₀ (fun _ h ↦ h))) ?_
      (a := 1) (by simp) ?_
    · intro z hz
      rw [hf',← Function.comp_assoc,hg']
      exact (inversion_eval z hz).symm
    · simp [hf,hg]
  let s : P → Y := fun x ↦ if x = OnePoint.infty then g 0 else f (sphereChartFinite x)
  have hs₀ (z : ℂ) : s (z : P) = f z := by simp [s]
  have hs₁ (x : P) (hx : x ∈ sphereChartInfty.source) :
      s x = g (sphereChartInfty x) := by
    rw [sphereChartInfty_source] at hx
    cases x with
    | infty => simp [s,inversionGL_smul_infty]
    | coe z =>
      have hz : z ≠ 0 := fun h ↦ hx (congrArg (fun t : ℂ ↦ (t : P)) h)
      rw [hs₀,sphereChartInfty_apply,inversionGL_smul_coe,ite_eq_right hz,sphereChartFinite_coe]
      exact he hz
  have hs : Continuous s := by
    refine continuous_iff_continuousAt.mpr ?_
    intro x
    cases x with
    | coe z =>
      have hz : (z : P) ∈ sphereChartFinite.source := by
        rw [sphereChartFinite_source]
        exact OnePoint.coe_ne_infty _
      refine (f.continuous.continuousAt.comp (sphereChartFinite.continuousAt hz)).congr ?_
      filter_upwards [sphereChartFinite.open_source.eventually_mem hz] with t ht
      rw [sphereChartFinite_source] at ht
      simp only [s,ite_eq_right (show t ≠ OnePoint.infty from ht),Function.comp_apply]
    | infty =>
      have hz : (OnePoint.infty : P) ∈ sphereChartInfty.source := by
        rw [sphereChartInfty_source]
        exact OnePoint.infty_ne_coe _
      refine (g.continuous.continuousAt.comp (sphereChartInfty.continuousAt hz)).congr ?_
      filter_upwards [sphereChartInfty.open_source.eventually_mem hz] with t ht
      exact (hs₁ t ht).symm
  refine ⟨⟨s,hs⟩,(hs₀ 1).trans hf,?_⟩
  intro x
  change p (s x) = x
  cases x with
  | coe z =>
    rw [hs₀]
    exact congrFun hf' z
  | infty =>
    have h : v 0 = OnePoint.infty := by simp [v,inversionGL_smul_coe]
    rw [show s OnePoint.infty = _ from ite_eq_left rfl]
    exact (congrFun hg' 0).trans h

theorem sphere_simplyConnected : SimplyConnectedSpace P := by
  let x := pt
  let p := pathCoverProj x
  let y := pathCoverBase x
  let : SimplyConnectedSpace (PathCover x) := simplyConnectedSpace_pathCover x
  have hp : IsCoveringMap p := pathCoverProj_isCoveringMap x
  obtain ⟨s,hs,hr⟩ := sphere_cover_section hp y rfl
  have hi : s ∘ p = id := hp.eq_of_comp_eq (s.continuous.comp hp.continuous)
    continuous_id (funext fun z ↦ hr (p z)) y hs
  let e : PathCover x ≃ₜ P :=
    { toFun := p
      invFun := s
      left_inv := fun z ↦ congrFun hi z
      right_inv := hr
      continuous_toFun := hp.continuous
      continuous_invFun := s.continuous }
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

theorem sphere_of_homeomorph (e : Y ≃ₜ P) : SimplyConnectedSpace Y := by
  let : SimplyConnectedSpace P := sphere_simplyConnected
  exact e.toHomotopyEquiv.simplyConnectedSpace

end KAWA.Uni
