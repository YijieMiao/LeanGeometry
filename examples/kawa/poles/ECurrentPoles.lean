module

public import EBarrierPoles
public import YGerm

/-! # Numerical null points and strict currents with regular potentials -/

public section
noncomputable section
namespace KAWA.CT
open Filter Set Function IsManifold
open scoped Manifold Topology ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 2100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)}
local notation "Q" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Q), X; 𝓘(ℝ, ℝ), ℝ⟯

open KAWA.Yau
variable {u : X → WithBot ℝ} {c : ℝ}

/-- A strict current gives the classical matrix lower bound in every
chart where its upper semicontinuous potential is finite and smooth.
A logarithmic representation is not required. -/
theorem current_off_poles {hp : IsKahler p} (h : RepresentsCurrent hp α c u)
    (hf : ∀ x, u x ≠ ⊥ → ContinuousAt u x ∧
      ContMDiffAt 𝓘(ℝ, Q) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (u y).unbotD 0) x) :
    ∀ (e : Chart n X) z, z ∈ e.val.target → u (e.val.symm z) ≠ ⊥ →
      c • metricMatrix p e z ≤ metricMatrix α e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (u y).unbotD 0) ∘ e.val.symm)) z) := by
  intro e z hz hx
  have hn := (hf _ hx).1.eventually_ne hx
  obtain ⟨g,hg⟩ := extend_smooth_germ (hn.mono fun y hy ↦ (hf y hy).2)
  have heq : ∀ᶠ y in 𝓝 (e.val.symm z), u y = ↑(g y) := by
    filter_upwards [hn,hg] with y hy hgy
    obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp hy
    rw [hgy,← hr,WithBot.unbotD_coe]
  have hi := h.upper_of_germ _ g heq g heq.self_of_nhds (heq.mono fun _ hy ↦ hy.le) e z hz rfl
  have hcomp := hg.comp_tendsto (e.val.continuousAt_symm hz)
  rw [metricMatrix_add,metricMatrix_ddC g e hz,
    (hcomp.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)] at hi
  exact hi

/-- This uses only the current inequality and smoothness off the pole set.
Resolutions are needed for the numerical definition on arbitrary varieties. -/
theorem null_poles_of_current {hp : IsKahler p} (ha : IsNef n X (classOf n X α))
    (hc : 0 < c) (h : RepresentsCurrent hp α c u)
    (hf : ∀ x, u x ≠ ⊥ → ContinuousAt u x ∧
      ContMDiffAt 𝓘(ℝ, Q) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (u y).unbotD 0) x)
    (hr : HasModifications n X) : integralNull α ⊆ {x | u x = ⊥} := by
  have hl := current_off_poles h hf
  obtain ⟨_,_,hu,_⟩ := h
  exact integralNull_subset_poles hp ha hu hf hc hl hr

/-- Every strict current with a logarithmic potential has poles along
the numerical null locus, without any additional upper-test assumption. -/
theorem null_poles_of_log_current {hp : IsKahler p} (ha : IsNef n X (classOf n X α))
    (hc : 0 < c) (h : RepresentsCurrent hp α c u) (hm : ∀ x, LogModelAt n u x)
    (hr : HasModifications n X) : integralNull α ⊆ {x | u x = ⊥} :=
  null_poles_of_current ha hc h (fun x hx ↦ ⟨(hm x).weak.continuousAt,(hm x).smooth hx⟩) hr

end KAWA.CT
