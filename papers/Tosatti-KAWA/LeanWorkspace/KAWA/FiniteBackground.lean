module

public import LeanWorkspace.KAWA.FlowClass
import LeanWorkspace.KAWA.MongeAmpere
public import LeanWorkspace.KAWA.RicciNormalization

/-! # KAWA §4, the printed and the corrected backgrounds at the level of forms -/

public section
namespace KAWA
open Set
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
variable [IsManifold 𝓘(ℂ, V(n)) ω X]
variable [T2Space X] [CompactSpace X]
variable {T : ℝ} {w₀ : ↥(closedForms n X)}

private theorem endpoint_slope {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : E) (hT : 0 < T) : T⁻¹ • (a - T • b - a) = -b := by
  rw [sub_right_comm, sub_self, zero_sub, smul_neg, inv_smul_smul₀ hT.ne']

private theorem printed_slope {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : E) (hT : 0 < T) :
    -(T⁻¹ • (a - (2 * Real.pi * T) • b - a)) = (2 * Real.pi) • b := by
  rw [mul_comm _ T, mul_smul, endpoint_slope _ _ hT, neg_neg]

theorem ricci_class_nonzero (h₀ : IsKahler w₀)
    (hf : classTime n X w₀ (firstChernClass w₀ h₀) ≠ ⊤) :
    classOf n X (ricciForm w₀ h₀) ≠ 0 := by
  intro he
  have h := (classTime_endpoint n X w₀ h₀ _ hf).2
  rw [firstChernClass, he, smul_zero, smul_zero, sub_zero] at h
  exact h ⟨_,h₀,rfl⟩

theorem printed_background_impossible (h₀ : IsKahler w₀) (hT : 0 < T)
    (hf : classTime n X w₀ (firstChernClass w₀ h₀) ≠ ⊤) :
    let α := w₀ - (2 * Real.pi * T) • ricciForm w₀ h₀
    let χ := T⁻¹ • (α - w₀)
    ¬ ∃ Ω : PositiveVolume n X, ricciVolume Ω = -χ := by
  rintro α χ ⟨Ω,hΩ⟩
  have hc : -χ = (2 * Real.pi) • ricciForm w₀ h₀ := by
    exact printed_slope w₀ (ricciForm w₀ h₀) hT
  have he : classOf n X (ricciVolume Ω) = classOf n X (ricciForm w₀ h₀) :=
    ricciVolume_class_eq _ _
  rw [hΩ, hc, map_smul] at he
  have hh : 2 * Real.pi = (1 : ℝ) :=
    smul_left_injective ℝ (ricci_class_nonzero h₀ hf) (he.trans (one_smul ℝ _).symm)
  exact (show (1 : ℝ) < 2 * Real.pi from
    (one_lt_two.trans_le Real.two_le_pi).trans (lt_mul_of_one_lt_left Real.pi_pos one_lt_two)).ne' hh

theorem corrected_background (h₀ : IsKahler w₀) (hT : 0 < T) :
    let α := w₀ - T • ricciForm w₀ h₀
    let χ := T⁻¹ • (α - w₀)
    ricciVolume (kahlerVolume w₀ h₀) = -χ ∧
    ∀ t : ℝ, T⁻¹ • ((T - t) • w₀ + t • α) = w₀ + t • χ ∧
      ∀ (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlow w₀ w T → t ∈ Ico 0 T →
        classOf n X (w₀ + t • χ) = classOf n X (w t) := by
  intro α χ
  have hc : χ = -ricciForm w₀ h₀ := by
    exact endpoint_slope w₀ (ricciForm w₀ h₀) hT
  have hr : ricciVolume (kahlerVolume w₀ h₀) = -χ := by
    rw [hc]
    exact (neg_neg (ricciForm w₀ h₀)).symm
  refine ⟨hr, ?_⟩
  intro t
  constructor
  · rw [hc]
    exact (interpolate_endpoint w₀ (ricciForm w₀ h₀) hT t).trans
      ((sub_eq_add_neg _ _).trans (congrArg (w₀ + ·) (smul_neg t (ricciForm w₀ h₀)).symm))
  · intro w hw ht
    obtain ⟨φ,_,_,hφ⟩ :=
      (kahlerRicciFlow_iff_potential hw.1 hw.2.2.choose _ hr hT).mp hw
    exact ((class_eq_iff n X _ _).mpr ⟨φ t,(hφ t ht).1⟩).symm

end KAWA
