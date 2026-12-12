module

public import LeanWorkspace.KAWA.Wirtinger
public import LeanWorkspace.KAWA.MetricDensity

/-! # Conjugate Wirtinger derivatives of Hermitian metric coefficients -/

public section
namespace KAWA
open Matrix Complex Filter
open scoped Matrix.Norms.Elementwise Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]

/-- The real differential is Hermitian in every real direction. -/
private theorem metricMatrix_fderiv_isHermitian (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (v : V(n)) :
    (fderiv ℝ (metricMatrix w e) z v).IsHermitian := by
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (starL ℝ).toContinuousLinearMap
  have he : L ∘ metricMatrix w e =ᶠ[𝓝 z] metricMatrix w e :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ (metricMatrix_isHermitian w e hy).eq
  have hd := (metricMatrix_smooth w e hz).differentiableAt (by simp)
  have h := (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  rw [he.fderiv_eq (𝕜 := ℝ)] at h
  exact congrArg (fun T ↦ T v) h.symm

/-- With antiholomorphic rows, ∂̄G is the conjugate transpose of ∂G. -/
theorem metricMatrix_wirtingerBar (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (v : V(n)) :
    wirtingerBar (metricMatrix w e) z v = (wirtinger (metricMatrix w e) z v)ᴴ := by
  erw [wirtingerBar, wirtinger, conjTranspose_smul, conjTranspose_sub, conjTranspose_smul,
    (metricMatrix_fderiv_isHermitian w e hz v).eq,
    (metricMatrix_fderiv_isHermitian w e hz (I • v)).eq, star_inv₀, star_ofNat,
    Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add]
  rfl

end KAWA
