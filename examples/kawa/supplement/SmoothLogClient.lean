module

import SmoothLog
import Mathlib.Util.AssertNoSorry

assert_no_sorry LeanGeometry.holderGraph.exists_smooth_log_ratio
#print axioms LeanGeometry.holderGraph.exists_smooth_log_ratio

namespace LeanGeometry.holderGraph
open Filter NormedSpace
open scoped Topology ContDiff

variable {P Q : Type*} {a b : Q → P} {d : Q → ℝ}
local notation "G" => (holderGraph a b d)

set_option maxHeartbeats 1200000

example (u : G) {c : ℝ} (hc : 0 < c) (hu : ∀ p, c ≤ u.val.1 p) :
    ∃ (F : G → G) (D : G ≃L[ℝ] G), ContDiffAt ℝ ∞ F u ∧ HasStrictFDerivAt F (D : G →L[ℝ] G) u ∧
      (∀ w p, (D w).val.1 p = w.val.1 p / u.val.1 p) ∧
      ∀ᶠ v in 𝓝 u, ∀ p, 0 < v.val.1 p ∧ (F v).val.1 p = Real.log (v.val.1 p / u.val.1 p) :=
  exists_smooth_log_ratio u hc hu

-- Pull back the logarithm along a smooth family of densities.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → G} {x : E} (hv : ContDiffAt ℝ ∞ v x)
    {c : ℝ} (hc : 0 < c) (hu : ∀ p, c ≤ (v x).val.1 p) :
    ∃ L : E → G, ContDiffAt ℝ ∞ L x ∧
      ∀ᶠ y in 𝓝 x, ∀ p, 0 < (v y).val.1 p ∧
        (L y).val.1 p = Real.log ((v y).val.1 p / (v x).val.1 p) := by
  obtain ⟨F,_,hF,_,_,he⟩ := exists_smooth_log_ratio (v x) hc hu
  exact ⟨F ∘ v,hF.comp x hv,hv.continuousAt.eventually he⟩

end LeanGeometry.holderGraph
