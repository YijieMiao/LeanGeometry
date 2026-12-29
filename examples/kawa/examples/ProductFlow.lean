module

public import ProductBasis
public import ProductVolume
public import ClassLifespan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # KAWA Example 3.15, arbitrary Kähler initial metrics on the product -/

public section
noncomputable section
namespace KAWA.SphereProduct
open Set Filter
open scoped ContDiff Manifold Topology
local notation "P" => OnePoint ℂ
local notation "S" => (OnePoint ℂ × OnePoint ℂ)
local notation "V" => (Fin 2 → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), S; 𝓘(ℝ, ℝ), ℝ⟯
local notation "d(" z "," i ")" => (1 + ‖z i‖ ^ 2)⁻¹ ^ 2
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

local notation "A₀" => classOf 2 S (fsPull 0)
local notation "A₁" => classOf 2 S (fsPull 1)

theorem product_chern {a : ↥(closedForms 2 S)} (ha : IsKahler a) :
    (2 * Real.pi) • firstChernClass a ha = (2 : ℝ) • (A₀ + A₁) := by
  rw [← ricciVolume_class ha (kahlerVolume (fsPull 0 + fsPull 1) prod_kahler),
    ← ricciForm,prod_ricci,map_smul,map_add]

theorem product_flow (a : ↥(closedForms 2 S)) (ha : IsKahler a) :
    (2 * Real.pi) • firstChernClass a ha = (2 : ℝ) • (A₀ + A₁) ∧
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ classOf 2 S a = r • A₀ + s • A₁ ∧
      let T := min (r/2) (s/2)
      (∀ t : ℝ, classOf 2 S a - (2 * Real.pi * t) • firstChernClass a ha = (r - 2*t) • A₀ + (s - 2*t) • A₁) ∧
      (∀ t : ℝ, classOf 2 S a - (2 * Real.pi * t) • firstChernClass a ha ∈ kahlerCone 2 S ↔ t < T) ∧
      flowTime a = ENNReal.ofReal T ∧
      (r = s → classOf 2 S a - (2 * Real.pi * T) • firstChernClass a ha = 0) ∧
      (r < s → classOf 2 S a - (2 * Real.pi * T) • firstChernClass a ha = (s-r) • A₁) ∧
      (s < r → classOf 2 S a - (2 * Real.pi * T) • firstChernClass a ha = (r-s) • A₀) ∧
      ∃ w, IsForwardMaximal a w (ENNReal.ofReal T) ∧
        (∀ t ∈ Ico 0 T, classOf 2 S (w t) = (r - 2*t) • A₀ + (s - 2*t) • A₁ ∧
          flowVol ha w t = (r - 2*t) * (s - 2*t) * kahlerMetricVolume prod_kahler) ∧
        Tendsto (flowVol ha w) (𝓝[<] T) (𝓝 0) := by
  obtain ⟨⟨r,s⟩,h,_⟩ := product_coordinates (classOf 2 S a)
  change classOf 2 S a = r • A₀ + s • A₁ at h
  obtain ⟨hr,hs⟩ := (product_cone_iff r s).mp ⟨a,ha,h⟩
  let T := min (r/2) (s/2)
  have hp : 0 < T := lt_min (half_pos hr) (half_pos hs)
  have he (t : ℝ) : classOf 2 S a - (2 * Real.pi * t) • firstChernClass a ha = (r - 2*t) • A₀ + (s - 2*t) • A₁ := by
    rw [h,mul_comm (2 * Real.pi) t,← smul_smul,product_chern ha]
    module
  have hc (t : ℝ) : classOf 2 S a - (2 * Real.pi * t) • firstChernClass a ha ∈ kahlerCone 2 S ↔ t < T := by
    rw [he,product_cone_iff,lt_min_iff]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have ht : flowTime a = ENNReal.ofReal T :=
    flowTime_of_class_test ha fun t _ ↦ (hc t).trans (ENNReal.ofReal_lt_ofReal_iff hp).symm
  obtain ⟨w,hw⟩ := forward_solution_at ha ht
  have hv (t : ℝ) (ht' : t ∈ Ico 0 T) :
      classOf 2 S (w t) = (r - 2*t) • A₀ + (s - 2*t) • A₁ ∧
      flowVol ha w t = (r - 2*t) * (s - 2*t) * kahlerMetricVolume prod_kahler := by
    have hl := (ENNReal.ofReal_lt_ofReal_iff hp).mpr ht'.2
    have hx := (hw.2.1.class_eq ha ht'.1 hl).trans (he t)
    have hy := hw.2.1.kahler_at_time ht'.1 hl
    exact ⟨hx,(flowVol_eq ha hy).trans (vol_eq hy hx)⟩
  have hz : r - 2*T = 0 ∨ s - 2*T = 0 := by
    rcases le_total (r/2) (s/2) with h₁|h₂
    · left
      rw [show T = r/2 from min_eq_left h₁]
      ring
    right
    rw [show T = s/2 from min_eq_right h₂]
    ring
  refine ⟨product_chern ha,r,s,hr,hs,h,he,hc,ht,?_,?_,?_,w,hw,hv,?_⟩
  · intro heq
    rw [he]
    have h₀ : r - 2*T = 0 := by rcases hz with h'|h' <;> linarith
    rw [h₀,show s - 2*T = 0 by linarith,zero_smul,zero_smul,zero_add]
  · intro hl
    have h₀ : r - 2*T = 0 := by
      rw [show T = r/2 from min_eq_left (by linarith)]
      ring
    rw [he,h₀,zero_smul,zero_add,show s - 2*T = s-r by linarith]
  · intro hl
    have h₁ : s - 2*T = 0 := by
      rw [show T = s/2 from min_eq_right (by linarith)]
      ring
    rw [he,h₁,zero_smul,add_zero,show r - 2*T = r-s by linarith]
  let v := fun t ↦ (r - 2*t) * (s - 2*t) * kahlerMetricVolume prod_kahler
  have hlim : Tendsto v (𝓝[<] T) (𝓝 (v T)) :=
    (show Continuous v by unfold v; fun_prop).continuousWithinAt
  have h0 : v T = 0 := by
    unfold v
    rcases hz with h'|h' <;> simp [h']
  rw [h0] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hp)] with t h₁ h₂
  exact (hv t ⟨le_of_lt h₂,h₁⟩).2.symm

end KAWA.SphereProduct
