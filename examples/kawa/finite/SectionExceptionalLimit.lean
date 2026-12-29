module

public import SectionBlowdownLimit
public import SectionLocalExceptional

/-! # Example 4.2, simultaneous flow, volume, singular set and smooth limit -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter Blowup
open scoped ContDiff Manifold Topology ENNReal
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


/-- Both inclusions hold for every maximal solution in this class. -/
theorem exceptional_limit {p : ↥(closedForms 2 Surface)} {w : ℝ → ↥(closedForms 2 Surface)}
    (hp : IsKahler p) (hc : classOf 2 Surface p = (4 : ℝ) • a - b)
    (hw : IsForwardMaximal p w (ENNReal.ofReal (1 / (2 * Real.pi)))) :
    let T := 1 / (2 * Real.pi)
    singularitySet w T = range exceptional ∧
    ∃ g : ↥(closedForms 2 offExceptional), OpenDomain.IsKahler g ∧
      SmoothTerminalOn offExceptional w T g := by
  obtain ⟨hl,hs⟩ := example_4_2_local hp hc hw
  exact ⟨Subset.antisymm hs (exceptional_subset_singularitySet hp hc hw),hl⟩

/-- The flow, its periods and its smooth limit all use the same witness.
The null locus in (2.4) is a separate assertion. -/
theorem example_4_2_convergence (p : ↥(closedForms 2 Surface)) (hp : IsKahler p)
    (h : classOf 2 Surface p = (4 : ℝ) • a - b) :
    letI := moduleTopology ℝ (H11 2 Surface)
    let T := 1 / (2 * Real.pi)
    0 < T ∧ flowTime p = ENNReal.ofReal T ∧
    classOf 2 Surface (p - T • ricciForm p hp) = a ∧
    period false (p - T • ricciForm p hp) = 0 ∧
    topPowerIntegral hp (p - T • ricciForm p hp) = 1 ∧
    IsNefAndBig hp a ∧ a ∉ kahlerCone 2 Surface ∧
    ∃ w, IsForwardMaximal p w (ENNReal.ofReal T) ∧
      Tendsto (fun t ↦ classOf 2 Surface (w t)) (𝓝[<] T) (𝓝 a) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hp w t) ∧
      (∀ t ∈ Ico 0 T, period false (w t) = 1 - 2 * Real.pi * t) ∧
      Tendsto (fun t ↦ period false (w t)) (𝓝[<] T) (𝓝 0) ∧
      Tendsto (flowVol hp w) (𝓝[<] T) (𝓝 (1/2)) ∧
      (singularitySet w T).Nonempty ∧
      singularitySet w T = range exceptional ∧
      (∃ g : ↥(closedForms 2 offExceptional), OpenDomain.IsKahler g ∧
        SmoothTerminalOn offExceptional w T g) ∧
      (∃ r : ℝ, 0 < r ∧ a + r • firstChernClass p hp = classOf 2 Surface p ∧
        T = r / (2 * Real.pi)) := by
  let := moduleTopology ℝ (H11 2 Surface)
  obtain ⟨hT,ht,he,hE,h2,hb,hk,w,hw,hc,hn,hp',hp0,hv,hs,hr⟩ := example_4_2_flow p hp h
  obtain ⟨hset,hlim⟩ := exceptional_limit hp h hw
  exact ⟨hT,ht,he,hE,h2,hb,hk,w,hw,hc,hn,hp',hp0,hv,hs,hset,hlim,hr⟩

end KAWA.Ruled
