module

public import SectionCorrection
public import LeanGeometry.KahlerRicciFlow.ScalarApplication

/-! # The corrected finite-time background and equation (4.1) -/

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


/-- A two-way statement for the given path on the exact half-open interval.
Smoothness and positivity of the metric are derived in the reverse direction. -/
theorem finite_scalar_equivalence (hb : IsKahler b) (ht : 0 < T) :
    let α := b - T • ricciForm b hb
    let B := fun t : ℝ ↦ T⁻¹ • ((T - t) • b + t • α)
    let Ω := kahlerVolume b hb
    IsKahlerRicciFlow b w T ↔
      ∃ φ : ℝ → C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯,
        SmoothScalarFamily (n := n) (fun q : X × ℝ ↦ φ q.2 q.1) T ∧ φ 0 = 0 ∧
        ∀ t ∈ Ico 0 T, w t = B t + ddC n X (φ t) ∧ IsKahler (B t + ddC n X (φ t)) ∧
          ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (B t + ddC n X (φ t)) Ω x) (Ico 0 T) t := by
  intro α B Ω
  let χ := T⁻¹ • (α - b)
  obtain ⟨hχ,hB⟩ := corrected_background hb ht
  have he : B = fun t ↦ b + t • χ := funext fun t ↦ (hB t).1
  rw [he]
  constructor
  · intro hw
    exact (kahlerRicciFlow_iff_potential hw.1 hw.2.2.choose Ω hχ ht).mp hw
  · rintro ⟨φ,hf,h0,h⟩
    have hs : SmoothMetricFamily w T := by
      intro e t z ht' hz
      obtain ⟨G,hG,heq⟩ := smooth_perturbed_form b χ hf e t z ht' hz
      refine ⟨G,hG,EventuallyEq.trans ?_ heq⟩
      filter_upwards [self_mem_nhdsWithin] with q hq
      simp only [(h q.1 hq.1).1]
    have hp : ∀ t ∈ Ico 0 T, IsKahler (w t) := fun t ht' ↦ by
      rw [(h t ht').1]
      exact (h t ht').2.1
    exact (kahlerRicciFlow_iff_potential hs hp Ω hχ ht).mpr ⟨φ,hf,h0,h⟩

/-- Agreement with the flow class at positive times already rules out the
printed interpolation. At zero the two backgrounds coincide. -/
theorem printed_background_class (hb : IsKahler b)
    (hw : IsForwardMaximal b w (ENNReal.ofReal T)) (t : ℝ) (h : t ∈ Ico 0 T) :
    let α := b - (2 * Real.pi * T) • ricciForm b hb
    classOf n X (T⁻¹ • ((T - t) • b + t • α)) = classOf n X (w t) ↔ t = 0 := by
  intro α
  obtain ⟨ht,_,_,_⟩ := finite_endpoint hb hw
  let β := b - T • ricciForm b hb
  have he : classOf n X (T⁻¹ • ((T - t) • b + t • β)) = classOf n X (w t) := by
    obtain ⟨_,hs⟩ := corrected_background hb ht
    rw [(hs t).1]
    exact (hs t).2 w (hw.2.1 T ht le_rfl) h
  rw [← he,map_smul,map_smul,map_add,map_add,map_smul _ t,map_smul _ t]
  constructor
  · intro hh
    by_contra hn
    have heq : classOf n X α = classOf n X β :=
      smul_right_injective _ hn (add_left_cancel (smul_right_injective _ (inv_ne_zero ht.ne') hh))
    exact (printed_endpoint_not_limit hb hw).1 (heq.trans (finite_representative_class hb T))
  · rintro rfl
    rw [zero_smul,zero_smul]

end KAWA
