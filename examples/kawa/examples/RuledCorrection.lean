module

public import RuledFlow
public import PlaneVolume
public import PlaneLine
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # KAWA Example 3.16, the normalizations on pages 9 and 26 -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


open Blowup

theorem hyperplane_square {p : ↥(closedForms 2 Surface)} (hp : IsKahler p) :
    topPowerIntegral hp (representative 1 0) =
      1 / (4 * Real.pi ^ 2) * topPowerIntegral Plane.fubiniStudy_kahler Plane.fubiniStudy ∧
    1 / (4 * Real.pi ^ 2) * topPowerIntegral Plane.fubiniStudy_kahler Plane.fubiniStudy = 1 :=
  ⟨(basis_intersections hp).1.trans Plane.normalized_self_intersection.symm,
    Plane.normalized_self_intersection⟩

/-- A geometric counterexample under the Riemannian convention.
The same solution witnesses the two distinct limits. -/
theorem normalization_counterexample :
    ∃ (p : ↥(closedForms 2 Surface)) (hp : IsKahler p),
      classOf 2 Surface p = (4 : ℝ) • a + (-1 : ℝ) • b ∧
      flowTime p = ENNReal.ofReal (1/(2*Real.pi)) ∧
      kahlerMetricVolume hp = 15/2 ∧ kahlerMetricVolume hp ≠ (4:ℝ)^2-(-1:ℝ)^2 ∧
      ∃ w, IsForwardMaximal p w (ENNReal.ofReal (1/(2*Real.pi))) ∧
        Tendsto (fun t ↦ topPowerIntegral hp (w t)) (𝓝[<] (1/(2*Real.pi))) (𝓝 1) ∧
        Tendsto (flowVol hp w) (𝓝[<] (1/(2*Real.pi))) (𝓝 (1/2)) ∧
        ¬ Tendsto (flowVol hp w) (𝓝[<] (1/(2*Real.pi))) (𝓝 1) := by
  let p := representative 4 (-1)
  have hp : IsKahler p := representative_kahler (by norm_num)
  have hc := representative_class 4 (-1)
  have hv := initial_volume hp hc
  norm_num at hv
  obtain ⟨_,_,_,_,_,ht,w,hw,_,_,hn⟩ := blowup_flow p hp hc
  obtain ⟨he,htop,hvol,_⟩ := hn (by norm_num)
  rw [he] at ht hw htop hvol
  simp only [neg_neg,show ((4:ℝ) + 3*(-1))^2 = 1 by norm_num] at ht hw htop hvol
  refine ⟨p,hp,hc,ht,hv,by rw [hv]; norm_num,w,hw,htop,hvol,?_⟩
  intro h
  have h' := tendsto_nhds_unique hvol h
  norm_num at h'

end KAWA.Ruled
