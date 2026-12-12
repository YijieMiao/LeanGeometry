module

public import LeanWorkspace.KAWA.CurvatureChange
import Mathlib.Tactic.FieldSimp

/-! # Scaling law for the full curvature norm, KAWA §6.3 -/

public section
namespace KAWA
open Matrix Filter Set
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise Kronecker ComplexOrder ENNReal
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => (Fin n → ℂ)

private theorem inv_scale {A : M} (h : A.PosDef) {c : ℝ} (hc : 0 < c) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ hc.ne',
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr h.det_pos.ne')]

private theorem symbol_scale (hw : IsKahler w₀) {c : ℝ} (hc : 0 < c)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (k : Fin n) :
    chernSymbol (c • w₀) e z k = chernSymbol w₀ e z k := by
  have hd := (metricMatrix_smooth w₀ e hz).differentiableAt (by simp)
  have he : metricMatrix (c • w₀) e = fun y ↦ c • metricMatrix w₀ e y :=
    funext (metricMatrix_smul c w₀ e)
  have hh (v : V) : wirtinger (metricMatrix (c • w₀) e) z v =
      c • wirtinger (metricMatrix w₀ e) z v := by
    erw [he, wirtinger, wirtinger, fderiv_fun_const_smul hd c]
    simp only [_root_.smul_apply, smul_comm Complex.I c, ← smul_sub, smul_comm (2 : ℂ)⁻¹ c]
  rw [chernSymbol, chernSymbol, metricMatrix_smul, inv_scale (metricMatrix_posDef hw e hz) hc,
    hh, Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ hc.ne']

private theorem components_scale (hw : IsKahler w₀) {c : ℝ} (hc : 0 < c)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    curvatureComponents (c • w₀) e z = c • curvatureComponents w₀ e z := by
  apply Matrix.ext
  rintro ⟨j,l⟩ ⟨i,k⟩
  have he : (fun y ↦ chernSymbol (c • w₀) e y k) =ᶠ[𝓝 z] fun y ↦ chernSymbol w₀ e y k :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ symbol_scale hw hc e hy k
  have hh : chernCurvature (c • w₀) e z k l = chernCurvature w₀ e z k l := by
    unfold chernCurvature wirtingerBar
    erw [he.fderiv_eq (𝕜 := ℝ)]
    rfl
  change (metricMatrix (c • w₀) e z * chernCurvature (c • w₀) e z k l) j i =
    c • (metricMatrix w₀ e z * chernCurvature w₀ e z k l) j i
  rw [metricMatrix_smul, hh, Matrix.smul_mul, Matrix.smul_apply]

theorem riemannNorm_smul (hw : IsKahler w₀) {c : ℝ} (hc : 0 < c) (x : X) :
    riemannNorm (c • w₀) x = c⁻¹ * riemannNorm w₀ x := by
  let e : Chart n X := ⟨chartAt V x, chart_mem_atlas _ x⟩
  have hz := e.val.map_source (show x ∈ e.val.source from mem_chart_source _ _)
  change curvatureNorm (c • w₀) e (e.val x) = c⁻¹ * curvatureNorm w₀ e (e.val x)
  simp only [curvatureNorm, metricMatrix_smul, inv_scale (metricMatrix_posDef hw e hz) hc,
    components_scale hw hc e hz, Matrix.smul_kronecker, Matrix.kronecker_smul,
    Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  conv_rhs => rw [← Real.sqrt_sq (inv_nonneg.mpr hc.le), ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp

end KAWA
