module

public import ProjectiveAtlas
public import CurveLevi
public import LeanGeometry.Geometry.Kahler.FirstChern
public import LeanGeometry.Geometry.Kahler.MetricTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # The Fubini–Study volume density in the two affine charts of the sphere -/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped Topology ContDiff Manifold

local notation "V" => (Fin 1 → ℂ)
local notation "P" => OnePoint ℂ

theorem curve_chartJac {X : Type*} [TopologicalSpace X] [ChartedSpace V X]
    (e f : Chart 1 X) (z : V) :
    chartJac e f z = fderiv ℂ (f.val ∘ e.val.symm) z (Pi.single 0 1) 0 := by
  simp [chartJac,LinearMap.toMatrix'_apply]

theorem curve_norm_sq_smooth (z : V) :
    ContDiffAt ℝ ∞ (fun w : V ↦ ‖w 0‖ ^ 2) z := by
  simp_rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  have hd := contDiffAt_apply ℝ (fun _ : Fin 1 ↦ ℂ) 0 z (n := ∞)
  have hr := Complex.reCLM.contDiff.contDiffAt.comp z hd
  have hi := Complex.imCLM.contDiff.contDiffAt.comp z hd
  exact (hr.mul hr).add (hi.mul hi)

namespace Sphere

/-- The positive density for i dz ∧ d z̄. In the reciprocal chart it has
the same expression, including at infinity. -/
@[expose] def fsVolume : PositiveVolume 1 P where
  density _ z := (1 + ‖z 0‖ ^ 2)⁻¹ ^ 2
  off e z hz := (hz (by rw [target_eq]; exact mem_univ z)).elim
  positive _ _ _ := by positivity
  smooth _ z _ := (contDiffAt_const.add (curve_norm_sq_smooth z)).inv (by positivity) |>.pow 2
  change e f z _ hx := by
    rw [curve_chartJac]
    rcases Sphere.change e f z hx with ⟨he,hd⟩|⟨hn,he,hd⟩
    · rw [he,hd]
      simp
    rw [hd,he,Pi.single_eq_same,Complex.normSq_eq_norm_sq,norm_div,norm_neg,norm_one,norm_pow,
      norm_inv]
    have hp : 0 < ‖z 0‖ := norm_pos_iff.mpr hn
    have h : 1 + ‖z 0‖⁻¹ ^ 2 = (1 + ‖z 0‖ ^ 2) / ‖z 0‖ ^ 2 := by
      field_simp
      ring
    rw [h]
    field_simp

end Sphere
end KAWA
