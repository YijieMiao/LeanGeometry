module

public import PlaneAdaptedForms
public import PlaneDuality
public import BiholoIntegral
public import RuledSupport

/-! # The line and the point in KAWA Example 3.16 in arbitrary homogeneous coordinates -/

public section
noncomputable section
namespace KAWA.Plane
open Set Ruled
open scoped ContDiff Manifold
local notation "W" => (Fin 3 → ℂ)
set_option maxHeartbeats 1900000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable (p : Space) (ℓ : W →ₗ[ℂ] ℂ) (h : ℓ p.rep ≠ 0)

theorem adapted_line_dual (u : ↥(closedForms 2 Space)) :
    let q := (2 * Real.pi)⁻¹ • fubiniStudy
    (topPowerIntegral fubiniStudy_kahler (u + q) -
      topPowerIntegral fubiniStudy_kahler u - topPowerIntegral fubiniStudy_kahler q) / 2 =
      topPowerIntegral Sphere.fubiniStudy_kahler (adaptedLineForm p ℓ h u) := by
  let g := projectiveDiffeomorph (adapt p ℓ h)
  let q := (2 * Real.pi)⁻¹ • fubiniStudy
  have hq : classOf 2 Space (biholoPull g q) = classOf 2 Space q := by
    unfold q g
    rw [biholoPull_smul,map_smul,biholoPull_fubiniStudy_class,map_smul]
  have ht (u : ↥(closedForms 2 Space)) :
      topPowerIntegral fubiniStudy_kahler u =
        topPowerIntegral fubiniStudy_kahler (biholoPull g u) :=
    (biholoPull_top g fubiniStudy_kahler u).symm.trans
      (topPowerIntegral_independent _ fubiniStudy_kahler _)
  dsimp only
  rw [ht (u + q),ht u,biholoPull_add,
    topPowerIntegral_eq_of_class_eq fubiniStudy_kahler
      (b := biholoPull g u + biholoPull g q) (a := biholoPull g u + q)
      (by rw [map_add,map_add,hq])]
  exact line_dual (biholoPull g u)

theorem adapted_class :
    (2 * Real.pi)⁻¹ • classOf 2 Surface (adaptedBlowdownForm p ℓ h fubiniStudy) = a := by
  rw [adaptedBlowdownForm_class,a]

theorem adapted_lifespan (u : ↥(closedForms 2 Surface)) (hu : IsKahler u) :
    let A := (2 * Real.pi)⁻¹ • classOf 2 Surface (adaptedBlowdownForm p ℓ h fubiniStudy)
    firstChernClass u hu = (3:ℝ) • A - b ∧
    ∃ x y : ℝ, classOf 2 Surface u = x • A + y • b ∧ 0 < -y ∧ -y < x ∧
      flowTime u = ENNReal.ofReal (min ((x+y)/(4*Real.pi)) (-y/(2*Real.pi))) := by
  dsimp only
  rw [adapted_class]
  exact ⟨chern hu,blowup_lifespan u hu⟩

end KAWA.Plane
