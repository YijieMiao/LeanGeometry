module

public import LeanWorkspace.KAWA.SingularSpeed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # KAWA Proposition 4.15 via the final time interval -/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "M(" m ")" => Matrix (Fin m) (Fin m) ℂ
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ}

open scoped ComplexOrder MatrixOrder
variable {χ : ↥(closedForms n X)} {ε S : ℝ} {u : X → ℝ}

private theorem final_interval {f : ℝ → ℝ} {r t T A ν M p : ℝ}
    (hr : r ∈ Ico 0 T) (ht : t ∈ Ico 0 T) (ha : 0 < A) (hp : p ≤ 0)
    (hv : 0 < ν) (hshort : (T-r)*A ≤ ν)
    (hinit : ∀ s ∈ Icc 0 r, -M ≤ f s)
    (hd : ∀ s ∈ Ico 0 T, ∃ d : ℝ, HasDerivWithinAt f d (Ico 0 T) s ∧ A*p-A ≤ d) :
    ν*p - (M+ν) ≤ f t := by
  rcases le_or_gt t r with h|h
  · linarith only [hinit t ⟨ht.1,h⟩,mul_nonpos_of_nonneg_of_nonpos hv.le hp,hv]
  have hc : ContinuousOn f (Icc r t) := by
    intro s hs
    have hs' : s ∈ Ico 0 T := ⟨hr.1.trans hs.1,hs.2.trans_lt ht.2⟩
    exact (hd s hs').choose_spec.1.continuousWithinAt.mono fun _ a ↦
      ⟨hr.1.trans a.1,a.2.trans_lt ht.2⟩
  have hi : ∀ s ∈ Ioo r t, ∃ d : ℝ, HasDerivAt f d s ∧ A*p-A ≤ d := by
    intro s hs
    have hs' : s ∈ Ioo 0 T := ⟨hr.1.trans_lt hs.1,hs.2.trans ht.2⟩
    obtain ⟨d,hd',hb⟩ := hd s ⟨hs'.1.le,hs'.2⟩
    exact ⟨d,hd'.hasDerivAt (Ico_mem_nhds hs'.1 hs'.2),hb⟩
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope f h hc
    (fun s hs ↦ (hi s hs).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨d,hd',hb⟩ := hi s hs
  rw [hd'.deriv] at he
  have hy := (le_div_iff₀ (sub_pos.mpr h)).mp (hb.trans_eq he)
  have hsmall := (mul_le_mul_of_nonneg_right (show t-r ≤ T-r by linarith only [ht.2]) ha.le).trans hshort
  linarith only [hinit r ⟨hr.1,le_rfl⟩,hy,hsmall,mul_le_mul_of_nonpos_right hsmall hp]

/-- Choose the terminal interval before choosing a flow. A single reference
solution controls the compact initial part by uniqueness. -/
theorem singular_potential_lower (hT : 0 < T) (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    (hu : Continuous u) (hn : ∀ x, 0 ≤ u x) (hb : ∀ x, u x ≤ 1)
    (hreg : ∀ x, 0 < u x → ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ u) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → 0 < u (e.val.symm z) →
      ε • metricMatrix w₀ e z ≤ metricMatrix (w₀ + T • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ u) ∘ e.val.symm)) z)) :
    ∀ ν : ℝ, 0 < ν → ∃ C : ℝ, 0 < C ∧
      ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
        ∀ t ∈ Ico 0 T, ∀ x : X, 0 < u x →
          ν * Real.log (u x) - C ≤ flowPotential hw.1 hw.2.2.choose Ω t x := by
  intro ν hv
  by_cases H : ∃ w, IsKahlerRicciFlow w₀ w T
  case neg => exact ⟨1,one_pos,fun w hw ↦ (H ⟨w,hw⟩).elim⟩
  obtain ⟨v,hv'⟩ := H
  obtain ⟨A,hA,h⟩ := singular_speed_lower hT h₀ Ω hχ hu hn hb hreg hε hbar
  let r := max 0 (T - ν/A)
  have hr : r ∈ Ico 0 T :=
    ⟨le_max_left _ _,max_lt hT (sub_lt_self _ (div_pos hv hA))⟩
  have hshort : (T-r)*A ≤ ν := (le_div_iff₀ hA).mp
    (sub_le_comm.mp (le_max_right (0 : ℝ) (T-ν/A)))
  have sub : Icc 0 r ⊆ Ico 0 T := fun _ hs ↦ ⟨hs.1,hs.2.trans_lt hr.2⟩
  obtain ⟨M,hM⟩ := (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := r))).exists_bound_of_continuousOn
    ((flowPotential_continuous hv'.1 hv'.2.2.choose Ω).mono (prod_mono_right sub))
  refine ⟨max 0 M + ν,add_pos_of_nonneg_of_pos (le_max_left _ _) hv,?_⟩
  intro w hw t ht x hx
  refine final_interval (f := fun s ↦ flowPotential hw.1 hw.2.2.choose Ω s x)
    hr ht hA (Real.log_nonpos hx.le (hb x)) hv hshort ?_ ?_
  · intro s hs
    have hEq := flowPotential_eq_of_deriv hw.1 hw.2.2.choose Ω
      (flowPotential_zero hv'.1 hv'.2.2.choose Ω hT) (fun a ha y ↦ by
        rw [← kahlerRicciFlow_unique hv' hw a ha]
        exact flowPotential_deriv hv'.1 hv'.2.2.choose Ω ha y) (sub hs)
    rw [← hEq]
    have hm := hM (x,s) ⟨mem_univ x,hs⟩
    rw [Real.norm_eq_abs] at hm
    exact (abs_le.mp (hm.trans (le_max_right 0 M))).1
  · intro s hs
    exact ⟨_,flowPotential_deriv hw.1 hw.2.2.choose Ω hs x,h w hw s hs x hx⟩

end KAWA
