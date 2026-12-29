module

public import FubiniStudy
public import CurveShrink
public import FSIntegral

/-! # Tosatti, KAWA Example 3.12 on the complex projective line, pp. 23–24 -/

public section
noncomputable section
namespace KAWA.Sphere
open Set Filter
open scoped Topology Manifold ENNReal
local notation "P" => OnePoint ℂ
local notation "V" => (Fin 1 → ℂ)
local notation "F" => classOf 1 (OnePoint ℂ) fubiniStudy
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


theorem fubiniStudy_integral : kahlerMetricVolume fubiniStudy_kahler = 2 * Real.pi := by
  apply fs_integral fubiniStudy_kahler ((0 : ℂ) : P) OnePoint.infty
  · exact finite_source
  · exact target_eq finite
  intro z
  rw [fubiniStudy_density]
  rfl

theorem fubiniStudy_top_integral :
    topPowerIntegral fubiniStudy_kahler fubiniStudy = 2 * Real.pi := by
  rw [topPowerIntegral_eq_volume fubiniStudy_kahler fubiniStudy_kahler]
  simp only [Nat.factorial_one,Nat.cast_one,one_mul]
  exact fubiniStudy_integral

theorem fubiniStudy_cone (x : H11 1 P) :
    x ∈ kahlerCone 1 P ↔ ∃ r : ℝ, 0 < r ∧ x = r • F := by
  constructor
  · rintro ⟨a,h,rfl⟩
    exact curve_kahler_class fubiniStudy_kahler h
  rintro ⟨r,hr,rfl⟩
  exact (curve_cone fubiniStudy_kahler r).mpr hr

/-- All initial Kähler metrics on the sphere, including non-Einstein data. -/
theorem projective_line_flow (a : ↥(closedForms 1 P)) (ha : IsKahler a) :
    (∀ (e : Chart 1 P) z, fubiniStudy.val e z =
      localDDC (fun y : V ↦ Real.log (1 + ‖y 0‖ ^ 2)) z) ∧
    topPowerIntegral fubiniStudy_kahler fubiniStudy = 2 * Real.pi ∧
    ricciForm fubiniStudy fubiniStudy_kahler = (2 : ℝ) • fubiniStudy ∧
    (2 * Real.pi) • firstChernClass a ha = (2 : ℝ) • F ∧
    (2 * Real.pi) • firstChernClass a ha ∈ kahlerCone 1 P ∧
    ∃ r : ℝ, 0 < r ∧ classOf 1 P a = r • F ∧
      kahlerMetricVolume ha = r * (2 * Real.pi) ∧
      (∀ t : ℝ, classOf 1 P a - (2 * Real.pi * t) • firstChernClass a ha =
        (r - 2*t) • F) ∧
      (∀ t : ℝ, classOf 1 P a - (2 * Real.pi * t) • firstChernClass a ha ∈
        kahlerCone 1 P ↔ 0 < r - 2*t) ∧
      flowTime a = ENNReal.ofReal (r/2) ∧
      classOf 1 P a - (2 * Real.pi * (r/2)) • firstChernClass a ha = 0 ∧
      ∃ w, IsForwardMaximal a w (ENNReal.ofReal (r/2)) ∧
        (∀ t ∈ Ico 0 (r/2), classOf 1 P (w t) = (r - 2*t) • F ∧
          flowVol ha w t = (r - 2*t) * (2 * Real.pi)) ∧
        Tendsto (flowVol ha w) (𝓝[<] (r/2)) (𝓝 0) := by
  have hc : (2 * Real.pi) • firstChernClass a ha = (2 : ℝ) • F := by
    rw [← ricciVolume_class ha (kahlerVolume fubiniStudy fubiniStudy_kahler),
      ← ricciForm,fubiniStudy_ricci,map_smul]
  obtain ⟨r,hr,h⟩ := curve_kahler_class fubiniStudy_kahler ha
  obtain ⟨ht,he,hk,h0,w,hw,hm,hl⟩ :=
    positive_curve_extinction fubiniStudy_kahler fubiniStudy_ricci ha hr h
  refine ⟨fubiniStudy_local,fubiniStudy_top_integral,fubiniStudy_ricci,hc,
    (fubiniStudy_cone _).mpr ⟨2,by norm_num,hc⟩,
    r,hr,h,?_,he,hk,ht,h0,w,hw,?_,hl⟩
  · rw [curve_volume_of_class fubiniStudy_kahler ha h,fubiniStudy_integral]
  intro t h'
  rw [← fubiniStudy_integral]
  exact hm t h'

end KAWA.Sphere
