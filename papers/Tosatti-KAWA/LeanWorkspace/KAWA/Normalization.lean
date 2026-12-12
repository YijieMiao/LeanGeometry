module

public import LeanWorkspace.KAWA.FlowClass
public import LeanWorkspace.KAWA.FlowInterval
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

/-! # The normalized equation (5.1) and the two time changes -/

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
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- The normalized equation is imposed in the space of alternating forms at
each chart point. Smoothness and the initial right derivative are included. -/
@[expose] def IsNormalizedFlow (w₀ : ↥(closedForms n X)) (w : ℝ → ↥(closedForms n X)) : Prop :=
  ∀ T : ℝ, 0 < T → SmoothMetricFamily w T ∧ w 0 = w₀ ∧
    ∃ hp : ∀ t ∈ Ico 0 T, IsKahler (w t),
      ∀ t (ht : t ∈ Ico 0 T), ∀ (e : Chart n X) z, z ∈ e.val.target →
        HasDerivWithinAt (fun s ↦ (w s).val e z)
          (-(ricciForm (w t) (hp t ht)).val e z - (w t).val e z) (Ico 0 T) t

theorem isNormalizedFlow_iff : IsNormalizedFlow w₀ w ↔
    ∀ T : ℝ, 0 < T → SmoothMetricFamily w T ∧ w 0 = w₀ ∧
      ∃ hp : ∀ t ∈ Ico 0 T, IsKahler (w t),
        ∀ t (ht : t ∈ Ico 0 T), ∀ (e : Chart n X) z, z ∈ e.val.target →
          HasDerivWithinAt (fun s ↦ (w s).val e z)
            (-(ricciForm (w t) (hp t ht)).val e z - (w t).val e z) (Ico 0 T) t := by
  rfl

@[expose] noncomputable def normalizeFlow (w : ℝ → ↥(closedForms n X)) (t : ℝ) :=
  Real.exp (-t) • w (Real.exp t - 1)

@[expose] noncomputable def denormalizeFlow (w : ℝ → ↥(closedForms n X)) (s : ℝ) :=
  (1+s) • w (Real.log (1+s))

omit [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ, V(n)) ω X]

theorem denormalize_normalize (w : ℝ → ↥(closedForms n X)) (ht : 0 ≤ t) :
    denormalizeFlow (normalizeFlow w) t = w t := by
  have h := add_pos_of_pos_of_nonneg one_pos ht
  rw [denormalizeFlow,normalizeFlow,Real.exp_neg,Real.exp_log h,add_sub_cancel_left,
    smul_smul,mul_inv_cancel₀ h.ne',one_smul]

theorem normalize_denormalize (w : ℝ → ↥(closedForms n X)) (t : ℝ) :
    normalizeFlow (denormalizeFlow w) t = w t := by
  rw [normalizeFlow,denormalizeFlow,add_sub_cancel,Real.log_exp,Real.exp_neg,
    smul_smul,inv_mul_cancel₀ (Real.exp_pos t).ne',one_smul]

theorem smooth_metric_change_time {a g : ℝ → ℝ} {S : ℝ} (hw : SmoothMetricFamily w S)
    (ha : ∀ t ∈ Ico 0 T, ContDiffAt ℝ ∞ a t)
    (hg : ∀ t ∈ Ico 0 T, ContDiffAt ℝ ∞ g t) (hm : MapsTo g (Ico 0 T) (Ico 0 S)) :
    SmoothMetricFamily (fun t ↦ a t • w (g t)) T := by
  intro e t z ht hz
  let F := fun p : ℝ × V(n) ↦ (g p.1,p.2)
  obtain ⟨G,hG,he⟩ := hw e _ _ (hm ht) hz
  have hF : ContDiffAt ℝ ∞ F (t,z) :=
    ((hg t ht).comp (t,z) contDiffAt_fst).prodMk contDiffAt_snd
  have hmap : MapsTo F (Ico 0 T ×ˢ e.val.target) (Ico 0 S ×ˢ e.val.target) :=
    fun _ hx ↦ ⟨hm hx.1,hx.2⟩
  have htend := hF.continuousAt.continuousWithinAt.tendsto_nhdsWithin hmap
  refine ⟨fun p ↦ a p.1 • G (F p),
    ((ha t ht).comp (t,z) contDiffAt_fst).smul (hG.comp (t,z) hF),?_⟩
  filter_upwards [htend.eventually he] with p hp
  rw [metricMatrix_smul]
  exact congrArg (a p.1 • ·) hp

theorem exp_time_maps (_hT : 0 < T) :
    MapsTo (fun t ↦ Real.exp t - 1) (Ico 0 T) (Ico 0 (Real.exp T - 1)) := by
  exact fun t ht ↦ ⟨sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht.1),
    sub_lt_sub_right (Real.exp_lt_exp.mpr ht.2) 1⟩

theorem log_time_maps (_hT : 0 < T) :
    MapsTo (fun s ↦ Real.log (1+s)) (Ico 0 T) (Ico 0 (Real.log (1+T))) := by
  intro s hs
  have hp := add_pos_of_pos_of_nonneg one_pos hs.1
  exact ⟨Real.log_nonneg (le_add_of_nonneg_right hs.1),
    Real.log_lt_log hp (add_lt_add_right hs.2 _)⟩

end KAWA
