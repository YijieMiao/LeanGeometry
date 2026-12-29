module

public import ECut
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith

/-! # Smooth extension of a truncated singular potential

Upper semicontinuity makes the cutoff vanish throughout a neighborhood
of each pole. At finite points the local smooth formula applies on a
whole neighborhood by continuity in the order topology. -/

public section
noncomputable section
namespace KAWA.CT
open Filter
open scoped Manifold Topology ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- Cut off the difference of an upper semicontinuous potential and
a smooth potential. Both conclusions describe germs on the manifold. -/
theorem smooth_cut_potential {u : X → WithBot ℝ} (hu : UpperSemicontinuous u)
    (hf : ∀ x, u x ≠ ⊥ → ContinuousAt u x ∧
      ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (u y).unbotD 0) x)
    {χ : ℝ → ℝ} (hs : ContDiff ℝ ∞ χ) (hz : ∀ x : ℝ, x ≤ 0 → χ x = 0)
    (v : FunR) (C : ℝ) :
    ∃ g : FunR, (∀ x, u x = ⊥ → ∀ᶠ y in 𝓝 x, g y = 0) ∧
      ∀ x, u x ≠ ⊥ → ∀ᶠ y in 𝓝 x, g y = χ ((u y).unbotD 0 - v y + C) := by
  classical
  let d (y : X) := (u y).unbotD 0 - v y + C
  let g (y : X) := if u y = ⊥ then 0 else χ (d y)
  have hzero (x : X) (hx : u x = ⊥) : ∀ᶠ y in 𝓝 x, g y = 0 := by
    let a := v x - 1 - C
    have ha : u x < (a : WithBot ℝ) := by rw [hx]; exact WithBot.bot_lt_coe _
    have hb : ∀ᶠ y in 𝓝 x, v x - 1 < v y :=
      (v.contMDiff x).continuousAt.eventually (lt_mem_nhds (by linarith))
    filter_upwards [hu x _ ha,hb] with y hy hy'
    by_cases h : u y = ⊥
    · exact ite_eq_left h
    rw [show g y = χ (d y) from ite_eq_right h]
    apply hz
    obtain ⟨b,hb'⟩ := WithBot.ne_bot_iff_exists.mp h
    rw [← hb',WithBot.coe_lt_coe] at hy
    unfold d
    rw [← hb',WithBot.unbotD_coe]
    unfold a at hy
    linarith
  have hval (x : X) (hx : u x ≠ ⊥) : ∀ᶠ y in 𝓝 x, g y = χ (d y) := by
    filter_upwards [(hf x hx).1.eventually_ne hx] with y hy
    exact ite_eq_right hy
  have hsm : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ,ℝ) ∞ g := by
    intro x
    by_cases hx : u x = ⊥
    · exact (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (hzero x hx)
    have hd : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ,ℝ) ∞ d x :=
      ((hf x hx).2.sub (v.contMDiff x)).add contMDiffAt_const
    have hχ : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ χ (d x) :=
      contMDiffAt_iff_contDiffAt.mpr hs.contDiffAt
    exact (hχ.comp x hd).congr_of_eventuallyEq (hval x hx)
  exact ⟨⟨g,hsm⟩,hzero,hval⟩

end KAWA.CT
