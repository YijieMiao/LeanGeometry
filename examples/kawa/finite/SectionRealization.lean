module

public import SectionEndpoint
import Mathlib.Tactic.Module

/-! # KAWA Proposition 4.1, with the time attached to each admissible shift -/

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

/-- Recover the shift giving this particular maximal solution.
The class path has its genuine left limit, including when that limit is zero. -/
theorem shift_of_finite_limit (hb : IsKahler b) (hp : IsKahler p)
    (hw : IsForwardMaximal p w (ENNReal.ofReal T)) :
    letI := moduleTopology ℝ (H11 n X)
    Tendsto (fun t ↦ classOf n X (w t)) (𝓝[<] T) (𝓝 a) →
      0 < 2 * Real.pi * T ∧ a + (2 * Real.pi * T) • firstChernClass b hb = classOf n X p ∧
      flowTime p = ENNReal.ofReal T := by
  let := moduleTopology ℝ (H11 n X)
  intro h
  obtain ⟨ht,he,_⟩ := finite_endpoint hp hw
  refine ⟨mul_pos (mul_pos zero_lt_two Real.pi_pos) ht,?_,he⟩
  rw [← (finite_class_limit_iff hp hw).mp h,firstChernClass_eq hp hb,sub_add_cancel]

/-- All shifts work, with every initial metric representing that shift. -/
theorem flow_of_positive_shift (hb : IsKahler b) (hn : IsNef n X a)
    (hk : a ∉ kahlerCone n X) {r : ℝ} (hr : 0 < r)
    (hp : IsKahler p) (he : classOf n X p = a + r • firstChernClass b hb) :
    letI := moduleTopology ℝ (H11 n X)
    let S := r / (2 * Real.pi)
    0 < S ∧ flowTime p = ENNReal.ofReal S ∧
      classOf n X p - (2 * Real.pi * S) • firstChernClass p hp = a ∧
      (∀ t : ℝ, classOf n X p - (2 * Real.pi * t) • firstChernClass p hp =
        (1 - 2 * Real.pi * t / r) • classOf n X p + (2 * Real.pi * t / r) • a) ∧
      (∀ t : ℝ, 0 ≤ t → (classOf n X p - (2 * Real.pi * t) • firstChernClass p hp ∈
        kahlerCone n X ↔ t < S)) ∧
      ∃ w, IsForwardMaximal p w (ENNReal.ofReal S) ∧ w 0 = p ∧
        (∀ t ∈ Ico 0 S, classOf n X (w t) = a + (r - 2 * Real.pi * t) • firstChernClass b hb) ∧
        Tendsto (fun t ↦ classOf n X (w t)) (𝓝[<] S) (𝓝 a) := by
  let := moduleTopology ℝ (H11 n X)
  let S := r / (2 * Real.pi)
  have hs : 0 < S := div_pos hr (mul_pos zero_lt_two Real.pi_pos)
  obtain ⟨ht,hα⟩ := shifted_lifespan hb hn hk hr hp he
  have hτ : classTime n X p (firstChernClass p hp) = ENNReal.ofReal S :=
    (flowTime_eq_classTime hp).symm.trans ht
  obtain ⟨_,_,w,h₀,hw,_⟩ := maximal_existence_time hp
  rw [hτ] at hw
  refine ⟨hs,ht,hα,?_,?_,w,hw,h₀,?_,(finite_class_limit_iff hp hw).mpr hα⟩
  · intro t
    have hdiv : 2 * Real.pi * t / r * r = 2 * Real.pi * t := div_mul_cancel₀ _ hr.ne'
    rw [firstChernClass_eq hp hb,he,sub_smul,one_smul,smul_add,smul_smul,hdiv]
    abel
  · intro t h
    rw [(classTime_spec n X p hp _).2.1 t h,hτ,ENNReal.ofReal_lt_ofReal_iff hs]
  · intro t h
    rw [hw.2.1.class_eq hp h.1 ((ENNReal.ofReal_lt_ofReal_iff hs).mpr h.2),
      firstChernClass_eq hp hb,he,sub_smul,add_sub_assoc]

/-- KAWA Proposition 4.1, pp. 26–27. The reference Kähler metric only
identifies the intrinsic Chern class. The initial metric on the left is
existential and the hypothesis uses the topological limit of its flow. -/
theorem proposition_4_1 (hb : IsKahler b) (hn : IsNef n X a) (hk : a ∉ kahlerCone n X) :
    letI := moduleTopology ℝ (H11 n X)
    (∃ p : ↥(closedForms n X), IsKahler p ∧
      ∃ (T : ℝ) (w : ℝ → ↥(closedForms n X)), 0 < T ∧ IsForwardMaximal p w (ENNReal.ofReal T) ∧
        Tendsto (fun t ↦ classOf n X (w t)) (𝓝[<] T) (𝓝 a)) ↔
      ∃ r : ℝ, 0 < r ∧ a + r • firstChernClass b hb ∈ kahlerCone n X := by
  let := moduleTopology ℝ (H11 n X)
  constructor
  · rintro ⟨p,hp,T,w,_,hw,h⟩
    obtain ⟨hr,he,_⟩ := shift_of_finite_limit hb hp hw h
    exact ⟨_,hr,p,hp,he.symm⟩
  · rintro ⟨r,hr,p,hp,he⟩
    obtain ⟨ht,_,_,_,_,w,hw,_,_,h⟩ := flow_of_positive_shift hb hn hk hr hp he
    exact ⟨p,hp,_,w,ht,hw,h⟩

end KAWA
