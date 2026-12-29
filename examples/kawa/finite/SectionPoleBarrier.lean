module

public import SectionLogPole
public import SectionLocalSingular
public import LeanGeometry.KahlerRicciFlow.SpeedBarrier
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A smooth background and a strict logarithmic barrier for a blowdown -/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ} {a : H11 n X}
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


/-- The choice of smooth representative of the terminal class is free. -/
theorem background_for_representative (hb : IsKahler b) (ht : 0 < T)
    (h : classOf n X p = classOf n X b - (2 * Real.pi * T) • firstChernClass b hb) :
    ∃ (χ : ↥(closedForms n X)) (Ω : PositiveVolume n X),
      ricciVolume Ω = -χ ∧ b + T • χ = p := by
  let χ := T⁻¹ • (p - b)
  have hχ : classOf n X χ = -(2 * Real.pi) • firstChernClass b hb := by
    rw [show χ = T⁻¹ • (p - b) from rfl,map_smul,map_sub,h,sub_right_comm,sub_self,
      zero_sub,smul_neg,smul_smul,mul_comm _ T,← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul,
      neg_smul]
  obtain ⟨F,_,hF⟩ := prescribed_ricci_volume hb _ hχ (kahlerVolume b hb)
  exact ⟨χ,scaleVolume _ F,hF,by unfold χ; rw [smul_inv_smul₀ ht.ne',add_sub_cancel]⟩

namespace Ruled
open scoped MatrixOrder ComplexOrder
local notation "V" => (Fin 2 → ℂ)

/-- The curvature of a single pole gives a fixed positive fraction of an arbitrary
initial metric, uniformly up to the exceptional divisor on its complement. -/
theorem exceptional_barrier (q : ↥(closedForms 2 Surface)) {s : ℝ} (hs : 0 < s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (e : Chart 2 Surface) z, z ∈ e.val.target →
      0 < poleWeight s (e.val.symm z) →
      ε • metricMatrix q e z ≤ metricMatrix ((2*s) • ambientForm) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ poleWeight s) ∘ e.val.symm)) z) := by
  obtain ⟨r,hr,h⟩ := negative_background_time (weighted_kahler hs hs) q
  refine ⟨-r,neg_pos.mpr hr,?_⟩
  intro e z hz hx
  rw [poleWeight_levi hs e z hx,← metricMatrix_add,
    show (2*s) • ambientForm + s • (baseForm - ambientForm) =
      s • ambientForm + s • baseForm by module,
    neg_smul,neg_le_iff_add_nonneg]
  have hh := (metricMatrix_posDef h e hz).posSemidef.nonneg
  rw [metricMatrix_add,metricMatrix_smul r] at hh
  simpa only [add_comm] using hh

/-- The complement of the exceptional curve as an open complex surface. -/
@[expose] def offExceptional : TopologicalSpace.Opens Surface :=
  ⟨(range exceptional)ᶜ,embedding_exceptional.isClosed_range.isOpen_compl⟩

theorem offExceptional_nonempty : Nonempty offExceptional := by
  let x : OnePoint ℂ := (0 : ℂ)
  exact ⟨⟨hyperplane x,fun h ↦ disjoint_sections.le_bot ⟨h,mem_range_self x⟩⟩⟩

end Ruled
end KAWA
