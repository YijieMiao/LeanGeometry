module

public import LeanGeometry.KahlerRicciFlow.ParabolicLinearization
public import SmoothDet
public import SmoothDescent
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Recentring the parabolic logarithmic determinant

Smoothness at the base point alone would give shrinking neighborhoods for
successive finite orders. Recenter the matrix and its determinant at every
admissible perturbation, using the already descended logarithm to bound
the determinant below.
-/

public section
noncomputable section
namespace KAWA
open Set Filter LeanGeometry
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {P Q X : Type*} {a b : Q → P} {d : Q → ℝ} {π : P → X} {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "G" => (holderGraph a b d)
local notation "H" => (holderGraph (π ∘ a) (π ∘ b) d)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
set_option maxHeartbeats 1500000

/-- Smoothness on the full positive locus of a descended log ratio near
each point where its formula holds on a neighborhood. -/
theorem smooth_log_at_variation (hπ : Function.Surjective π)
    (A : P → M) (B : P → E →L[ℝ] M)
    {c : ℝ} (hc : 0 < c) (hd : ∀ p, c ≤ (A p).det.re)
    (ha : ∀ i j, ∃ u v : G, ∀ p, u.val.1 p = (A p i j).re ∧ v.val.1 p = (A p i j).im)
    (hb : ∀ i j, ∃ L S : E →L[ℝ] G, ∀ w p,
      (L w).val.1 p = (B p w i j).re ∧ (S w).val.1 p = (B p w i j).im)
    (F : E → H) (x : E) (hpos : ∀ p, (A p + B p x).PosDef)
    (he : ∀ᶠ y in 𝓝 x, ∀ p, (F y).val.1 (π p) =
      Real.log ((A p + B p y).det.re / (A p).det.re)) :
    ContDiffAt ℝ ∞ F x := by
  let C := fun p ↦ A p + B p x
  have hp (p : P) : 0 < (C p).det.re := (Complex.pos_iff.mp (hpos p).det_pos).1
  have hbound (p : P) : c * Real.exp (-‖F x‖) ≤ (C p).det.re := by
    have h := ((holderGraph.norm_le_iff (F x) (norm_nonneg _)).mp le_rfl).1 (π p)
    rw [Real.norm_eq_abs] at h
    have hl := (abs_le.mp h).1
    rw [he.self_of_nhds] at hl
    have hp' := hc.trans_le (hd p)
    have hs : Real.exp (-‖F x‖) ≤ (C p).det.re / (A p).det.re :=
      (Real.le_log_iff_exp_le (div_pos (hp p) hp')).mp hl
    exact (mul_le_mul_of_nonneg_right (hd p) (Real.exp_pos _).le).trans
      ((mul_comm _ _).trans_le ((le_div_iff₀ hp').mp hs))
  have hv (i j : Fin n) : ∃ u v : G, ∀ p,
      u.val.1 p = (C p i j).re ∧ v.val.1 p = (C p i j).im := by
    obtain ⟨u,v,hu⟩ := ha i j
    obtain ⟨L,R,hL⟩ := hb i j
    exact ⟨u + L x,v + R x,fun p ↦ ⟨congrArg₂ (· + ·) (hu p).1 (hL x p).1,
      congrArg₂ (· + ·) (hu p).2 (hL x p).2⟩⟩

  obtain ⟨f,D,hf,_,_,hf'⟩ := holderGraph.exists_smooth_log_det_ratio C B
    (mul_pos hc (Real.exp_pos _)) hbound (fun p ↦
      (Complex.pos_iff.mp (hpos p).det_pos).2.symm) hv hb
  have eqn : ∀ᶠ y in 𝓝 (0 : E), ∀ p,
      (f y).val.1 p = (F (x+y)).val.1 (π p) - (F x).val.1 (π p) := by
    have h : Tendsto (fun y ↦ x + y) (𝓝 (0 : E)) (𝓝 x) := by
      simpa using! (continuous_const.add continuous_id : Continuous (fun y : E ↦ x+y)).tendsto 0
    filter_upwards [h.eventually he,hf'] with y hy hfy
    intro p
    have ha' := (hc.trans_le (hd p)).ne'
    rw [(hfy p).2,hy p,he.self_of_nhds p,map_add,← add_assoc]
    change Real.log ((C p + B p y).det.re / (C p).det.re) =
      Real.log ((C p + B p y).det.re / (A p).det.re) - Real.log ((C p).det.re / (A p).det.re)
    rw [Real.log_div (hfy p).1.ne' (hp p).ne',Real.log_div (hfy p).1.ne' ha',
      Real.log_div (hp p).ne' ha',sub_sub_sub_cancel_right]
  have hov : ∀ᶠ y in 𝓝 (0 : E), ∀ p q, π p = π q → (f y).val.1 p = (f y).val.1 q := by
    filter_upwards [eqn] with y hy p q h
    rw [hy,hy,h]
  obtain ⟨g,hg,heg⟩ := holderGraph.exists_smooth_descent hπ hf hov
  have eq : ∀ᶠ y in 𝓝 (0 : E), g y + F x = F (x + y) := by
    filter_upwards [eqn,heg] with y hy he'
    apply holderGraph.ext
    intro u
    obtain ⟨p,rfl⟩ := hπ u
    change (g y).val.1 (π p) + (F x).val.1 (π p) = _
    rw [he',hy,sub_add_cancel]
  have hs : ContDiffAt ℝ ∞ (fun y ↦ y - x) x := contDiffAt_id.sub contDiffAt_const
  have hx : ContDiffAt ℝ ∞ g (x-x) := by rwa [sub_self]
  refine ((hx.comp (f := fun y ↦ y - x) x hs).add (contDiffAt_const (c := F x))).congr_of_eventuallyEq ?_
  have ht : Tendsto (fun y ↦ y-x) (𝓝 x) (𝓝 (0 : E)) := by
    simpa using hs.continuousAt.tendsto
  filter_upwards [ht.eventually eq] with y h
  exact (by simpa [Function.comp_def,add_sub_cancel] using h.symm)

end KAWA
