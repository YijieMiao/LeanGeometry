module

public import LeanWorkspace.KAWA.FlowSpeed
public import LeanWorkspace.KAWA.BarrierHessian
public import LeanWorkspace.KAWA.SingularMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The singular comparison quantity in KAWA Lemma 4.10 -/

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
private theorem singular_test_derivative (hw : IsKahlerRicciFlow w₀ w T)
    (Ω : PositiveVolume n X) (S : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hp : IsKahler (w t)) (x : X) :
    HasDerivAt (fun s ↦ (S - s) * kahlerLog (w s) Ω x +
      flowPotential hw.1 hw.2.2.choose Ω s x + (n : ℝ) * s)
      ((S - t) * (-scalarCurvature (w t) hp x) + (n : ℝ)) t := by
  have hd := (flowPotential_deriv hw.1 hw.2.2.choose Ω (t := t) ⟨ht.1.le, ht.2⟩ x).hasDerivAt
    (Ico_mem_nhds ht.1 ht.2)
  have h := ((((hasDerivAt_id' t).const_sub S).fun_mul
    (hw.hasDerivAt_kahlerLog Ω ht hp x)).fun_add hd).fun_add
      ((hasDerivAt_id' t).const_mul (n : ℝ))
  convert h using 1
  ring

/-- The comparison may start at zero. Only the affine background at S is tested. -/
theorem singular_speed_comparison (hT : 0 < T) (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    (hu : Continuous u) (hn : ∀ x, 0 ≤ u x) (hb : ∀ x, u x ≤ 1)
    (hreg : ∀ x, 0 < u x → ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ u) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → 0 < u (e.val.symm z) →
      ε • metricMatrix w₀ e z ≤ metricMatrix (w₀ + S • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ u) ∘ e.val.symm)) z)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
      ∀ t ∈ Ico 0 T, ∀ x : X, 0 < u x →
        Real.log (u x) + -((S-t) * kahlerLog (w t) Ω x +
          flowPotential hw.1 hw.2.2.choose Ω t x + (n : ℝ) * t) ≤ M := by
  have hc : Continuous (fun x ↦ -(S * kahlerLog w₀ Ω x)) := by
    rw [kahlerLog_eq h₀ Ω]
    exact (continuous_const.mul (volumeLogRatio (kahlerVolume w₀ h₀) Ω).contMDiff.continuous).neg
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro w hw t ht x hx
  let φ := flowPotential hw.1 hw.2.2.choose Ω
  let F := fun p : X × ℝ ↦ -((S - p.2) * kahlerLog (w p.2) Ω p.1 +
    φ p.2 p.1 + (n : ℝ) * p.2)
  have hcont : ContinuousOn F (univ ×ˢ Ico 0 T) :=
    (((((continuous_const (y := S)).sub continuous_snd).continuousOn.mul
      (hw.1.continuousOn_kahlerLog hw.2.2.choose Ω)).add
        (flowPotential_continuous hw.1 hw.2.2.choose Ω)).add
          ((continuous_const (y := (n : ℝ))).mul continuous_snd).continuousOn).neg
  have hi (y : X) (hy : 0 < u y) : Real.log (u y) + F (y,0) ≤ max M 0 := by
    apply (add_le_of_nonpos_left (Real.log_nonpos hy.le (hb y))).trans
    have hzero : φ 0 y = 0 := by
      unfold φ
      rw [flowPotential_zero hw.1 hw.2.2.choose Ω hT]
      rfl
    simp only [F, sub_zero, hw.2.1, hzero, add_zero, mul_zero]
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    exact (hM y (mem_univ y)).trans (le_max_left _ _)
  have hsub : Icc 0 t ⊆ Ico 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  refine singular_parabolic_maximum (f := F) hu hn (hcont.mono (prod_mono_right hsub)) hi ?_ x hx
    (show t ∈ Icc 0 t from ⟨ht.1, le_rfl⟩)
  intro s hs y hy hm
  have hs' : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hst : s ∈ Ico 0 T := ⟨hs.1.le, hs'.2⟩
  have hp := hw.2.2.choose s hst
  let v := volumeLogRatio (kahlerVolume (w s) hp) Ω
  have hmin : IsLocalMin (fun z ↦ ((S-s) • v + φ s) z - (Real.log ∘ u) z) y := by
    filter_upwards [hu.continuousAt.eventually (lt_mem_nhds hy)] with z hz
    change (S-s) * v y + φ s y - Real.log (u y) ≤ (S-s) * v z + φ s z - Real.log (u z)
    have h := hm z hz
    simp only [F, kahlerLog_eq hp Ω] at h
    unfold v
    linarith only [h]
  have hL := barrier_trace_at_min (U := {z | 0 < u z}) hp hy (hreg y hy)
    ((S-s) • v + φ s) hmin h₀ hε hbar
  have he := heat_second hp (φ s) s (hw.potential_form Ω hχ hst) Ω hχ S y
  refine ⟨_, (singular_test_derivative hw Ω S hs' hp y).neg.hasDerivWithinAt, ?_⟩
  unfold v at hL
  linarith only [he, hL]

end KAWA
