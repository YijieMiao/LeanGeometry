module

public import SectionCollapse
public import SphereTransport
public import ProductFlow
public import RuledFlow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Applications of KAWA §4.5 to Examples 3.12, 3.15 and 3.16 -/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8

private theorem all_maximal_collapse {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {p : ↥(closedForms n X)} {T : ℝ} (hp : IsKahler p) {w : ℝ → ↥(closedForms n X)}
    (hw : IsForwardMaximal p w (ENNReal.ofReal T))
    (h : Tendsto (flowVol hp w) (𝓝[<] T) (𝓝 0)) :
    ∀ (τ : ℝ≥0∞) v, IsForwardMaximal p v τ →
      τ = ENNReal.ofReal T ∧ singularitySet v T = univ := by
  intro τ v hv
  obtain ⟨htime,he⟩ := hw.unique hv
  subst τ
  have hT := ENNReal.ofReal_pos.mp hw.1
  have hl : Tendsto (flowVol hp v) (𝓝[<] T) (𝓝 0) := by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)]
      with t h₁ h₂
    rw [flowVol,flowVol,he (show 0 ≤ t ∧ ENNReal.ofReal t < ENNReal.ofReal T from
      ⟨le_of_lt h₂,(ENNReal.ofReal_lt_ofReal_iff hT).mpr h₁⟩)]
  exact ⟨rfl,(collapsed_finite_time hp hv
    ((collapsed_iff_volume_tendsto_zero hp hv).mpr hl)).2.2.2.2⟩

local notation "P" => OnePoint ℂ
local notation "J" => 𝓘(ℂ, Fin 1 → ℂ)

/-- The extinction time depends only on the initial area and the whole
projective line is singular there, including for non-Einstein initial metrics. -/
theorem projective_line_collapse {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin 1 → ℂ) X] [IsManifold J ω X] [T2Space X] [CompactSpace X]
    (g : Diffeomorph J J X P ω) {p : ↥(closedForms 1 X)} (hp : IsKahler p) :
    let T := kahlerMetricVolume hp / (4 * Real.pi)
    (∃ w, IsForwardMaximal p w (ENNReal.ofReal T)) ∧
      ∀ (τ : ℝ≥0∞) v, IsForwardMaximal p v τ →
        τ = ENNReal.ofReal T ∧ singularitySet v T = univ := by
  obtain ⟨_,_,_,_,_,_,r,_,_,hA,_,_,_,_,w,hw,_,hl⟩ := projective_line_transport g hp
  have he : kahlerMetricVolume hp / (4 * Real.pi) = r / 2 := by
    rw [hA]
    field_simp
    ring
  dsimp only
  rw [he]
  exact ⟨⟨w,hw⟩,all_maximal_collapse hp hw hl⟩

namespace SphereProduct
local notation "S" => (OnePoint ℂ × OnePoint ℂ)

/-- Even when the endpoint class is nonzero, both time orderings on the
product of two projective lines give singularities at every point. -/
theorem product_collapse (p : ↥(closedForms 2 S)) (hp : IsKahler p) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
      classOf 2 S p = r • classOf 2 S (fsPull 0) + s • classOf 2 S (fsPull 1) ∧
      let T := min (r/2) (s/2)
      (∃ w, IsForwardMaximal p w (ENNReal.ofReal T)) ∧
        ∀ (τ : ℝ≥0∞) v, IsForwardMaximal p v τ →
          τ = ENNReal.ofReal T ∧ singularitySet v T = univ := by
  obtain ⟨_,r,s,hr,hs,he,_,_,_,_,_,_,w,hw,_,hl⟩ := product_flow p hp
  exact ⟨r,s,hr,hs,he,⟨w,hw⟩,all_maximal_collapse hp hw hl⟩

end SphereProduct

namespace Ruled

/-- The collapsed branch of the one-point blowup includes the equality
case, when the fiber and exceptional curve contract at the same time. -/
theorem blowup_collapse (p : ↥(closedForms 2 Surface)) (hp : IsKahler p)
    {x y : ℝ} (he : classOf 2 Surface p = x • a + y • b) (hc : x ≤ -3*y) :
    let T := (x+y)/(4*Real.pi)
    (∃ w, IsForwardMaximal p w (ENNReal.ofReal T)) ∧
      ∀ (τ : ℝ≥0∞) v, IsForwardMaximal p v τ →
        τ = ENNReal.ofReal T ∧ singularitySet v T = univ := by
  obtain ⟨_,_,_,_,_,_,w,hw,_,h,_⟩ := blowup_flow p hp he
  obtain ⟨ht,_,hl⟩ := h hc
  rw [ht] at hw hl
  exact ⟨⟨w,hw⟩,all_maximal_collapse hp hw hl⟩

end Ruled
end KAWA
