module

public import SectionPoleBarrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! # Smooth local convergence in the noncollapsed branch of KAWA Example 3.16 -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter Blowup
open scoped ContDiff Manifold Topology ENNReal
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open scoped MatrixOrder ComplexOrder

instance inhabitedComplement : Nonempty offExceptional := offExceptional_nonempty

/-- A positive multiple of the pullback class has an explicit logarithmic
barrier. No assumption about the null locus, the singularity set, the
curvature, or a potential is needed. -/
theorem smooth_off_exceptional {p : ↥(closedForms 2 Surface)} {T r : ℝ}
    {w : ℝ → ↥(closedForms 2 Surface)} (hp : IsKahler p) (ht : 0 < T)
    (hc : classOf 2 Surface p - (2 * Real.pi * T) • firstChernClass p hp = r • a)
    (hr : 0 < r) (hw : IsKahlerRicciFlow p w T) :
    (∃ g : ↥(closedForms 2 offExceptional), OpenDomain.IsKahler g ∧
      SmoothTerminalOn offExceptional w T g) ∧ singularitySet w T ⊆ range exceptional := by
  let s := r / (4 * Real.pi)
  have hs : 0 < s := by unfold s; positivity
  have he : classOf 2 Surface ((2*s) • ambientForm) =
      classOf 2 Surface p - (2 * Real.pi * T) • firstChernClass p hp := by
    rw [hc,a,map_smul,smul_smul]
    have h : 2*s = r * (2 * Real.pi)⁻¹ := by unfold s; field_simp; norm_num
    rw [h]
  obtain ⟨χ,Ω,hΩ,hform⟩ := background_for_representative hp ht he
  obtain ⟨ε,hε,hbar⟩ := exceptional_barrier p hs
  rw [← hform] at hbar
  have hu := poleWeight_continuous hs
  have hn := fun x ↦ (poleWeight_bounds hs x).1
  have h1 := fun x ↦ (poleWeight_bounds hs x).2
  have hreg := poleWeight_regular hs
  obtain ⟨g,hg,hlim,houtside⟩ := singular_metric_limit ht hp Ω hΩ hu hn h1 hreg hε hbar hw
    offExceptional (fun x hx ↦ (poleWeight_pos_iff hs x).mpr hx)
  exact ⟨⟨g,hg,hlim⟩,fun x hx ↦ by
    by_contra h
    exact houtside x h hx⟩

theorem example_4_2_local {p : ↥(closedForms 2 Surface)} {w : ℝ → ↥(closedForms 2 Surface)}
    (hp : IsKahler p) (hc : classOf 2 Surface p = (4 : ℝ) • a - b)
    (hw : IsForwardMaximal p w (ENNReal.ofReal (1 / (2 * Real.pi)))) :
    let T := 1 / (2 * Real.pi)
    (∃ g : ↥(closedForms 2 offExceptional), OpenDomain.IsKahler g ∧
      SmoothTerminalOn offExceptional w T g) ∧ singularitySet w T ⊆ range exceptional := by
  have ht : 0 < 1 / (2 * Real.pi) := by positivity
  refine smooth_off_exceptional hp ht ?_ one_pos (hw.2.1 _ ht le_rfl)
  rw [hc,chern,mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  module

end KAWA.Ruled
