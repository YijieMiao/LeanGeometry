module

public import ShiftAtCenter
public import ShiftTrial
public import DimensionHeat

/-!
# Short-time existence and uniqueness of the Kähler–Ricci flow

Tosatti, *KAWA lecture notes on the Kähler-Ricci flow*, arXiv:1508.04823v5,
Theorem 3.5, pp. 14–16. The delayed trial solves the scalar equation
on a common time prefix. The localized shift argument provides all spatial
orders on that same prefix. Time regularity, the initial face, reconstruction
and uniqueness are supplied by the trial recovery theorem.
-/

public section
namespace KAWA
open Set Filter LocalShift
open scoped Manifold Topology ContDiff NNReal ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 3400000

/-- KAWA Theorem 3.5. The time interval and its unique smooth solution
are obtained from the initial Kähler metric alone. -/
theorem short_time_existence (g₀ : KahlerMetric n X) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃! w : ↥(Ico 0 ε) → KahlerMetric n X, SolvesKRF hε g₀ w := by
  by_cases hn : n = 0
  · subst n
    exact ⟨1,zero_lt_one,exists_flow_zero_dim g₀ 1 zero_lt_one⟩
  obtain ⟨m,hm,⟨E⟩⟩ := exists_real_coordinates n hn
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  refine (exists_shift_trial g₀).elim fun c h =>
    h.elim fun hc h => h.elim fun s h => h.elim fun e h => h.elim fun K h => h.elim fun U h =>
    h.elim fun hU h => h.elim fun hK h => h.elim fun hcov h => h.elim fun S h =>
    h.elim fun hS h => h.elim fun ψ h => h.elim fun hψ h => h.elim fun _ h =>
    h.elim fun hg h => h.elim fun hH h => h.elim fun h₀ h => ?_
  have hw := smoothMetricFamily_of_potential (c • g₀.val) (-ricciForm g₀.val g₀.property) hψ
  let α : ℝ≥0 := 1/2
  have ha : 0 < α := by unfold α; norm_num
  have hl : α < 1 := by unfold α; norm_num
  refine (h α ha hl).elim fun F h => h.elim fun D h => ?_
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  refine (hpos.and h.2).exists.elim fun ε h => h.elim fun hε h =>
    h.elim fun u hu => ?_
  have he : ε < 1 := hu.2.2.2.2.1
  refine ⟨c⁻¹ * ε,mul_pos (inv_pos.mpr hc) hε,hu.2.2.2.2.2.2.2 ε hε le_rfl ?_⟩
  intro i hi x hx
  exact exists_localized_shift E ha hl (fun j => (hU j).1) (fun j => (hU j).2.1)
    hK hcov hS hε.le hw (fun t ht => hg t ⟨ht.1,ht.2.trans_lt hS⟩)
    hH h₀ u F D hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 ⟨i,hi⟩ x hx he

end KAWA
