module

public import RuledForms
public import RuledLeviPositive

/-! # Kähler representatives on the incidence surface -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


theorem weighted_kahler {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IsKahler (r • ambientForm + s • baseForm) := by
  apply (isKahler_iff_posDef _).mpr
  intro e z hz
  obtain ⟨i,j,rfl⟩ := chart_cases e
  refine ⟨metricMatrix _ _ _,?_,metricMatrix_eval _ _ hz⟩
  rw [weighted_matrix]
  exact weighted_posDef hr hs j z

end KAWA.Ruled
