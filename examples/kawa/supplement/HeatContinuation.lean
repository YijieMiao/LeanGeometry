module

public import TimeAdvance
public import TimeShifts
import all TimeAdvance
import all LeanGeometry.KahlerRicciFlow.HeatFreezing

/-!
# From an initial strip to the full autonomous heat problem

No uniform lower bound on the strip width across the frozen metrics is
needed. The initial trace test is made on a covering chart.
-/

public section
namespace KAWA
open Set Filter LeanGeometry
open scoped Topology Manifold ContDiff
set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1800000

local notation "J" => (Icc (0 : ℝ) 1)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
  {α S : ℝ} {w : ℝ → ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "P" => ChartPoints s K
local notation "D" => (potentialDomain s e K U α)
local notation "G" => (chartForcing s e K α)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "π" => (chartPoint (s := s) (K := K) e)


local notation "clip" => (projIcc (0 : ℝ) 1 zero_le_one)
local notation "Z" => (⟨0,by simp⟩ : ↥J)
variable {b : ↥(closedForms n X)}
omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
/-- Autonomous short-interval solvability implies full surjectivity on
the same domain without prescribing or solving for nonzero initial data. -/
theorem surjective_heat_of_initial_interval (hα : 0 < α) (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (T : ↥D →L[ℝ] ↥G)
    (he : ∀ u (p : P), (T u).val.1 (π p) =
      chartHeat (fun q ↦ metricMatrix b (e q.1) q.2.val.2) u p)
    {δ : ℝ} (hd : 0 < δ)
    (sol : ∀ f : ↥G, ∃ u : ↥D, ∀ p : P, p.2.val.1 ≤ δ →
      (T u).val.1 (π p) = f.val.1 (π p)) :
    Function.Surjective T := by
  let p (q : P) : ↥G →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ y.val.1 (π q)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine by_strips T (fun q : P ↦ q.2.val.1) (fun q ↦ q.2.property.1.2)
    p (separates hc) hd sol ?_
  intro a f hz
  refine (forcing_left_shift hα a f).elim fun g hg ↦ ?_
  refine (sol g).elim fun u hu ↦ ?_
  have hzero (x : X) : u.val.2.1.val.1 (x,Z) = 0 := by
    obtain ⟨i,hi,hx,hy⟩ := hc x
    let q (t : ↥J) : P := ⟨⟨i,hi⟩,⟨(t.val,(e i).val x),t.property,interior_subset hy⟩⟩
    have hq (t : ↥J) : π (q t) = (x,t) := Prod.ext ((e i).val.left_inv hx) rfl
    have H := hz (q a) le_rfl
    change f.val.1 (π (q a)) = 0 at H
    rw [hq] at H
    have hf := (heat_at_time_zero (b := b) u (q Z) rfl).symm.trans
      ((he u _).symm.trans (hu (q Z) hd.le))
    rw [hq,hg] at hf
    dsimp only at hf
    rw [zero_add,projIcc_of_mem _ a.property] at hf
    exact hf.trans H
  refine (potential_right_shift hα a u hzero).elim fun v hv ↦ ⟨v,fun q hq ↦ ?_⟩
  let t := clip (q.2.val.1 - a.val)
  let r : P := ⟨q.1,⟨(t.val,q.2.val.2),t.property,q.2.property.2⟩⟩
  have ht : t.val ≤ δ := by
    by_cases h : q.2.val.1 ≤ a.val
    · unfold t
      rw [projIcc_of_le_left _ (sub_nonpos.mpr h)]
      exact hd.le
    have hm : q.2.val.1 - a.val ∈ J :=
      ⟨sub_nonneg.mpr (le_of_not_ge h),(sub_le_self _ a.property.1).trans q.2.property.1.2⟩
    unfold t
    rw [projIcc_of_mem _ hm]
    exact sub_le_iff_le_add'.mpr hq
  have hmove := moved_forcing (a := a) (e := e) (s := s) (K := K) f g hg hz q
  exact (eval_shift T he a u v hv q).trans ((hu r ht).trans hmove)

end KAWA
