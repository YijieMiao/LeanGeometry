module

public import CTNormalExtension
public import CTUpperTest
public import LeanGeometry.Geometry.Kahler.MetricTrace

/-!
# From one local Levi bound to upper tests in every chart

At a finite value the second derivative test compares a C² germ with any
smooth upper test. The resulting inequality is between globally defined
forms, so the ordinary matrix transformation law suffices on all overlaps.
At a pole no real-valued test can touch the function.
-/

public section
noncomputable section
namespace KAWA.CT
open Matrix Set Filter
open scoped Manifold ContDiff Topology MatrixOrder ComplexOrder

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

/-- A touching test function has larger Levi matrix. -/
theorem levi_le_of_touching {f g : V → ℝ} {a : V}
    (hf : ContDiffAt ℝ 2 f a) (hg : ContDiffAt ℝ 2 g a)
    (he : f a = g a) (hle : ∀ᶠ z in 𝓝 a, f z ≤ g z) :
    levi f a ≤ levi g a := by
  have hm : IsLocalMax (f - g) a := by
    change ∀ᶠ z in 𝓝 a, f z - g z ≤ f a - g a
    rw [he, sub_self]
    exact hle.mono fun _ h ↦ sub_nonpos.mpr h
  have h₂ : ContDiffAt ℝ 2 ((f - g) ∘ (chartAt V a).symm) (chartAt V a a) := hf.sub hg
  have hh : levi (f - g) a ≤ 0 := chartHessian_nonpos h₂ hm
  have ha := levi_add (hf.sub hg) hg
  rw [show (fun y ↦ f y - g y + g y) = f from funext fun y ↦ sub_add_cancel _ _] at ha
  rw [ha]
  exact add_le_of_nonpos_left hh

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {b p : ↥(closedForms n X)} {u : X → WithBot ℝ} {x : X} {c : ℝ}

theorem UpperLeviAt.of_bot (hx : u x = ⊥) : UpperLeviAt b p c u x := by
  intro f hf
  exact False.elim (WithBot.coe_ne_bot (hf.symm.trans hx))

/-- A single finite C² chart germ gives the intrinsic upper-test inequality.
The value `u` only needs to agree with it on a neighborhood. -/
theorem UpperLeviAt.of_chart (e : Chart n X) (hx : x ∈ e.val.source)
    {F : V → ℝ} (hF : ContDiffAt ℝ 2 F (e.val x))
    (hu : ∀ᶠ z in 𝓝 (e.val x), u (e.val.symm z) = ↑(F z))
    (hL : c • metricMatrix b e (e.val x) ≤ metricMatrix p e (e.val x) +
      levi F (e.val x)) : UpperLeviAt b p c u x := by
  intro f hf htest d z hz he
  have hy := e.val.map_source hx
  have ht := (e.val.continuousAt_symm hy).tendsto
  rw [e.val.left_inv hx] at ht
  have hfe : F (e.val x) = (f ∘ e.val.symm) (e.val x) := by
    apply WithBot.coe_eq_coe.mp
    rw [← hu.self_of_nhds, Function.comp_apply, e.val.left_inv hx, hf]
  have hfg : ∀ᶠ y in 𝓝 (e.val x), F y ≤ (f ∘ e.val.symm) y := by
    filter_upwards [hu, ht.eventually htest] with y hy' htest'
    exact WithBot.coe_le_coe.mp (hy' ▸ htest')
  have hle := levi_le_of_touching hF ((smooth_in_chart f e hy).of_le (by simp)) hfe hfg
  have hchart : metricMatrix (c • b) e (e.val x) ≤
      metricMatrix (p + ddC n X f) e (e.val x) := by
    rw [metricMatrix_smul, metricMatrix_add, metricMatrix_ddC f e hy]
    exact hL.trans (add_le_add_right hle _)
  have hdx : d.val.symm z ∈ e.val.source := he.symm ▸ hx
  rw [← metricMatrix_smul, metricMatrix_change (c • b) d e hz hdx,
    metricMatrix_change (p + ddC n X f) d e hz hdx]
  generalize hJ : LinearMap.toMatrix' (fderiv ℂ (e.val ∘ d.val.symm) z).toLinearMap = J
  rw [he]
  apply Matrix.le_iff.mpr
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (Matrix.le_iff.mp hchart).conjTranspose_mul_mul_same _

/-- Apply the regular-locus bound in one chart without requiring any
derivative at a pole or a prescribed finite value for the real part there. -/
theorem UpperLeviAt.of_regular_chart (e : Chart n X) (hx : x ∈ e.val.source)
    (hreg : u x ≠ ⊥ → ∃ F : V → ℝ, ContDiffAt ℝ 2 F (e.val x) ∧
      (∀ᶠ z in 𝓝 (e.val x), u (e.val.symm z) = ↑(F z)) ∧
      c • metricMatrix b e (e.val x) ≤ metricMatrix p e (e.val x) +
        leviMatrix (fderiv ℝ (fderiv ℝ F) (e.val x))) :
    UpperLeviAt b p c u x := by
  by_cases h : u x = ⊥
  · exact UpperLeviAt.of_bot h
  obtain ⟨F, hF, hu, hL⟩ := hreg h
  exact UpperLeviAt.of_chart e hx hF hu hL

end KAWA.CT
