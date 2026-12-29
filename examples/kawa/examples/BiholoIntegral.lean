module

public import VolumeTransfer
public import LeanGeometry.Geometry.Kahler.FormOpen
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases

/-! # Invariance of signed top integrals under biholomorphism, in every dimension -/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped Topology ContDiff Manifold
variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (Fin n → ℂ) M] [ChartedSpace (Fin n → ℂ) N]
  [IsManifold 𝓘(ℂ,Fin n → ℂ) ω M] [IsManifold 𝓘(ℂ,Fin n → ℂ) ω N]
  [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
local notation "V" => (Fin n → ℂ)
local notation "J" => 𝓘(ℂ,V)
set_option maxHeartbeats 1300000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

omit [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N] in
theorem biholoPull_add (g : Diffeomorph J J M N ω) (p q : ↥(closedForms n N)) :
    biholoPull g (p+q) = biholoPull g p + biholoPull g q := by
  apply closedForm_ext
  intro e z hz
  let f := achart V (g (e.val.symm z))
  have hx : g (e.val.symm z) ∈ f.val.source := mem_chart_source _ _
  ext v
  have he : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  change _ = (biholoPull g p).val e z v + (biholoPull g q).val e z v
  rw [he,biholoPull_eval _ _ _ f hz hx,biholoPull_eval _ _ _ f hz hx,
    biholoPull_eval _ _ _ f hz hx]
  rfl

theorem biholoPull_top (g : Diffeomorph J J M N ω) {b : ↥(closedForms n N)}
    (hb : IsKahler b) (q : ↥(closedForms n N)) :
    topPowerIntegral (biholoPull_kahler g hb) (biholoPull g q) = topPowerIntegral hb q := by
  obtain ⟨P,_,hp⟩ := topPowerIntegral_polynomial (biholoPull_kahler g hb)
    (biholoPull g q) (biholoPull g b)
  obtain ⟨Q,_,hq⟩ := topPowerIntegral_polynomial hb q b
  have hm : ∀ᶠ t : ℝ in atTop, IsKahler (q + t • b) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      tendsto_inv_atTop_zero.eventually (eventually_kahler_variation hb q)] with t ht ha
    have hh := ha.smul ht
    rwa [smul_add,smul_inv_smul₀ ht.ne',add_comm] at hh
  obtain ⟨r,hr⟩ := eventually_atTop.1 hm
  have he : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Ioi_infinite r).mono ?_
    intro t ht
    have hk := hr t (le_of_lt ht)
    change P.eval t = Q.eval t
    rw [hp,hq,← biholoPull_smul,← biholoPull_add,topPowerIntegral_eq_volume _ (biholoPull_kahler g hk),
      topPowerIntegral_eq_volume _ hk,← kahlerMetricVolume,← kahlerMetricVolume,
      biholoPull_volume]
  have h0 := (hp 0).symm.trans ((congrArg (Polynomial.eval 0) he).trans (hq 0))
  simpa only [zero_smul,add_zero] using h0

end KAWA
