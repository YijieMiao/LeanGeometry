module

public import MaximalTime
public import LeanGeometry.KahlerRicciFlow.FiniteBackground
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-!
# The limiting class at finite maximal time

Tosatti, KAWA lectures v5, §4.1, pp. 26–27. We take the left limit of
the cohomology path in its real module topology. Arbitrary values of the
total function outside the solution interval play no role.
-/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ} {a : H11 n X}
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

/-- Finiteness at a maximal endpoint forces a boundary class. -/
theorem finite_endpoint (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T)) :
    0 < T ∧ flowTime b = ENNReal.ofReal T ∧
    IsNef n X (classOf n X b - (2 * Real.pi * T) • firstChernClass b hb) ∧
    classOf n X b - (2 * Real.pi * T) • firstChernClass b hb ∉ kahlerCone n X := by
  have ht := ENNReal.ofReal_pos.mp hw.1
  have he := (isForwardMaximal_iff.mp hw).2.2.symm
  refine ⟨ht,he,?_⟩
  rw [flowTime_eq_classTime hb] at he
  have ha := classTime_endpoint n X b hb _ (he.trans_ne ENNReal.ofReal_ne_top)
  simpa only [he, ENNReal.toReal_ofReal ht.le] using ha

/-- Actual convergence of the classes of the evolving metrics. -/
theorem tendsto_finite_class (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T)) :
    letI := moduleTopology ℝ (H11 n X)
    Tendsto (fun t ↦ classOf n X (w t)) (𝓝[<] T)
      (𝓝 (classOf n X b - (2 * Real.pi * T) • firstChernClass b hb)) := by
  let := moduleTopology ℝ (H11 n X)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (H11 n X)
  let := ModuleTopology.continuousSMul ℝ (H11 n X)
  have ht := ENNReal.ofReal_pos.mp hw.1
  have hc : Continuous (fun t : ℝ ↦ classOf n X b - (2 * Real.pi * t) • firstChernClass b hb) :=
    by fun_prop
  apply (hc.tendsto T |>.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with t h h'
  exact (hw.2.1.class_eq hb (le_of_lt h') ((ENNReal.ofReal_lt_ofReal_iff ht).mpr h)).symm

/-- Algebraic linear functionals separate cohomology classes, and are
continuous for the module topology. No dimension assumption is needed. -/
theorem finite_class_limit_iff (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T)) :
    letI := moduleTopology ℝ (H11 n X)
    Tendsto (fun t ↦ classOf n X (w t)) (𝓝[<] T) (𝓝 a) ↔
      classOf n X b - (2 * Real.pi * T) • firstChernClass b hb = a := by
  let := moduleTopology ℝ (H11 n X)
  constructor
  · intro ha
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
    intro f
    have hc : Continuous f := IsModuleTopology.continuous_of_linearMap f
    rw [map_sub,sub_eq_zero]
    exact tendsto_nhds_unique ((hc.tendsto _).comp (tendsto_finite_class hb hw))
      ((hc.tendsto _).comp ha)
  · rintro rfl
    exact tendsto_finite_class hb hw

theorem finite_class_boundary (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T)) :
    letI := moduleTopology ℝ (H11 n X)
    let α := classOf n X b - (2 * Real.pi * T) • firstChernClass b hb
    Tendsto (fun t ↦ classOf n X (w t)) (𝓝[<] T) (𝓝 α) ∧
      IsNef n X α ∧ α ∉ kahlerCone n X ∧ α ∈ frontier (kahlerCone n X : Set (H11 n X)) := by
  let := moduleTopology ℝ (H11 n X)
  obtain ⟨_,_,hn,hk⟩ := finite_endpoint hb hw
  refine ⟨tendsto_finite_class hb hw,hn,hk,?_⟩
  rw [(isOpen_kahlerCone n X).frontier_eq]
  exact ⟨hn,hk⟩

/-- Every metric in the shifted class has precisely this finite lifespan.
The limiting class is expressed using that metric's own Chern representative. -/
theorem shifted_lifespan (hb : IsKahler b) (hn : IsNef n X a) (hk : a ∉ kahlerCone n X)
    {r : ℝ} (hr : 0 < r) (hp : IsKahler p)
    (he : classOf n X p = a + r • firstChernClass b hb) :
    flowTime p = ENNReal.ofReal (r / (2 * Real.pi)) ∧
      classOf n X p - (2 * Real.pi * (r / (2 * Real.pi))) • firstChernClass p hp = a := by
  let := moduleTopology ℝ (H11 n X)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (H11 n X)
  have hc := isOpen_kahlerCone n X
  have hf : a ∈ frontier (kahlerCone n X : Set (H11 n X)) := by
    rw [hc.frontier_eq]
    exact ⟨hn,hk⟩
  rw [flowTime_eq_classTime hp,classTime_eq,firstChernClass_eq hp hb,he]
  refine ⟨coneTime_of_shift_mem hc hf hr ⟨p,hp,he⟩,?_⟩
  rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero), add_sub_cancel_right]

theorem realize_finite_endpoint (hb : IsKahler b) {a : H11 n X}
    (hn : IsNef n X a) (hk : a ∉ kahlerCone n X)
    (hs : ∃ r : ℝ, 0 < r ∧ a + r • firstChernClass b hb ∈ kahlerCone n X) :
    ∃ (w₀ : ↥(closedForms n X)) (h₀ : IsKahler w₀) (T : ℝ) (w : ℝ → ↥(closedForms n X)),
      0 < T ∧ IsForwardMaximal w₀ w (ENNReal.ofReal T) ∧
      classOf n X w₀ - (2 * Real.pi * T) • firstChernClass w₀ h₀ = a := by
  obtain ⟨r,hr,p,hp,he⟩ := hs
  obtain ⟨ht,hα⟩ := shifted_lifespan hb hn hk hr hp he
  have hT := div_pos hr (mul_pos zero_lt_two Real.pi_pos)
  obtain ⟨w,hw⟩ := exists_forwardMaximal_iff.mpr ⟨ENNReal.ofReal_pos.mpr hT,ht.symm⟩
  exact ⟨p,hp,_,w,hT,hw,hα⟩

end KAWA
