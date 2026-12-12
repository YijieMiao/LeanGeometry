module

public import LeanWorkspace.KAWA.KahlerVolume
public import LeanWorkspace.KAWA.VolumeRicci
public import LeanWorkspace.KAWA.KahlerTime
import Mathlib.Tactic.Abel

/-!
# KAWA §§2.2, 3.2. Ricci forms in the log-determinant presentation

This uses the right-hand side of the local Ricci formula. Identification
with the trace of the curvature of the Chern connection is a separate step.
-/

public section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]

theorem localDDC_const_add (c : ℝ) (g : V(n) → ℝ) (z : V(n)) :
    localDDC (fun y ↦ c + g y) z = localDDC g z := by
  simp only [localDDC, fderiv_const_add]

variable [IsManifold 𝓘(ℂ, V(n)) ω X]
variable [CompactSpace X] [T2Space X]
variable {w b : ↥(closedForms n X)}

/-- Kähler Ricci form in the log determinant presentation. -/
@[expose] noncomputable def ricciForm (w : ↥(closedForms n X)) (hw : IsKahler w) :
    ↥(closedForms n X) := ricciVolume (kahlerVolume w hw)

theorem ricciForm_apply (hw : IsKahler w) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    (ricciForm w hw).val e z =
      -localDDC (fun u ↦ Real.log (metricMatrix w e u).det.re) z := by
  have he : Real.log ∘ (kahlerVolume w hw).density e =ᶠ[𝓝 z]
      (fun y ↦ Real.log (n.factorial : ℝ) + Real.log (metricMatrix w e y).det.re) := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    rw [Function.comp_apply, kahlerVolume_apply hw e hy,
      Real.log_mul (factorial_pos_real n).ne' (metricMatrix_det_pos hw e hy).ne']
  rw [ricciForm, ricciVolume_apply _ e hz, localDDC_congr he,
    localDDC_const_add _ (fun u ↦ Real.log (metricMatrix w e u).det.re)]

theorem ricciForm_sub (hw : IsKahler w) (hb : IsKahler b) :
    ricciForm w hw - ricciForm b hb =
      ddC n X (volumeLogRatio (kahlerVolume b hb) (kahlerVolume w hw)) :=
  ricciVolume_sub _ _

/-- The chosen witness is irrelevant by firstChernClass_eq. -/
@[expose] noncomputable def firstChernClass (w : ↥(closedForms n X)) (hw : IsKahler w) :
    H11 n X := (2 * Real.pi)⁻¹ • classOf n X (ricciForm w hw)

theorem firstChernClass_eq (hw : IsKahler w) (hb : IsKahler b) :
    firstChernClass w hw = firstChernClass b hb := by
  unfold firstChernClass ricciForm
  rw [ricciVolume_class_eq (kahlerVolume w hw) (kahlerVolume b hb)]

theorem ricciVolume_class (hw : IsKahler w) (Ω : PositiveVolume n X) :
    classOf n X (ricciVolume Ω) = (2 * Real.pi) • firstChernClass w hw := by
  rw [firstChernClass, smul_inv_smul₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  exact ricciVolume_class_eq _ _

/-- KAWA §3.2. Solve the prescribed volume Ricci equation by changing the
reference volume by the exponential of a global potential in the quotient. -/
theorem prescribed_ricci_volume (hw : IsKahler w) (χ : ↥(closedForms n X))
    (hχ : classOf n X χ = -(2 * Real.pi) • firstChernClass w hw) (Ω : PositiveVolume n X) :
    ∃ F : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯,
      χ = -ricciVolume Ω + ddC n X F ∧ ricciVolume (scaleVolume Ω F) = -χ := by
  have he : classOf n X χ = classOf n X (-ricciVolume Ω) := by
    rw [hχ, ← neg_one_smul ℝ (ricciVolume Ω), map_smul, neg_one_smul, ricciVolume_class hw Ω, neg_smul]
  obtain ⟨F, hF⟩ := (class_eq_iff n X _ _).mp he
  exact ⟨F, hF, by rw [ricciVolume_scale, hF]; abel⟩

theorem background_with_volume (hw : IsKahler w) (T : ℝ) (hT : 0 < T)
    (ht : ENNReal.ofReal T < classTime n X w (firstChernClass w hw)) :
    ∃ η : ↥(closedForms n X), IsKahler η ∧
      classOf n X η = classOf n X w - (2 * Real.pi * T) • firstChernClass w hw ∧
      let χ := T⁻¹ • (η - w)
      classOf n X χ = -(2 * Real.pi) • firstChernClass w hw ∧
      (∀ t ∈ Icc (0 : ℝ) T, w + t • χ = T⁻¹ • ((T - t) • w + t • η) ∧
        IsKahler (w + t • χ)) ∧ ∃ Ω : PositiveVolume n X, ricciVolume Ω = -χ := by
  obtain ⟨η, hη, he, hχ, hp⟩ := positive_background n X w hw _ T hT ht
  obtain ⟨F, _, hF⟩ := prescribed_ricci_volume hw _ hχ (kahlerVolume w hw)
  exact ⟨η, hη, he, hχ, hp, scaleVolume _ F, hF⟩

end KAWA
