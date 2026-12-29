module

public import IntrinsicOrderOverlap
import LeanGeometry.Geometry.Kahler.GlobalPotential
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# The complex structure on a real Kähler coordinate space

The standard complex structure is orthogonal for the underlying real
pairing and intertwines the differentials of holomorphic transitions.
-/

public section
noncomputable section
namespace KAWA.RealChart

open Complex Matrix
open scoped Manifold ContDiff Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

/-- The standard complex structure as a continuous real linear map. -/
@[expose] def chartJ (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  I • ContinuousLinearMap.id ℝ (Fin n → ℂ)

theorem chartJ_apply (v : V) : chartJ n v = I • v := rfl

theorem chartJ_sq (v : V) : chartJ n (chartJ n v) = -v := by
  rw [chartJ_apply,chartJ_apply,smul_smul,I_mul_I,neg_one_smul]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

/-- Orthogonality for the real metric induced by the Kähler form. -/
theorem chartMetric_chartJ (g : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (u v : V) :
    chartMetric g e z (chartJ n u) (chartJ n v) = chartMetric g e z u v := by
  rw [chartMetric_apply g e hz,chartMetric_apply g e hz,metricMatrix_eval g e hz,
    metricMatrix_eval g e hz,chartJ_apply,chartJ_apply,star_smul,Complex.star_def,conj_I,
    mulVec_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,dotProduct_smul,
    smul_smul,neg_mul,I_mul_I,neg_neg,one_smul]

/-- Holomorphic coordinate changes preserve the complex structure. -/
theorem chartJ_change [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] (e f : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hy : e.val.symm z ∈ f.val.source) (u : V) :
    let A := fderiv ℝ (f.val ∘ e.val.symm) z
    A (chartJ n u) = chartJ n (A u) := by
  dsimp only
  have hd := (chart_change_contDiffAt e f hz hy).differentiableAt (by simp)
  rw [hd.fderiv_restrictScalars ℝ,chartJ_apply,chartJ_apply]
  exact map_smul (fderiv ℂ (f.val ∘ e.val.symm) z) I u

end KAWA.RealChart
