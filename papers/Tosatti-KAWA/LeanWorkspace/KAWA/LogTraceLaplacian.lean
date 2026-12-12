module

public import LeanWorkspace.KAWA.TraceBarrier
public import LeanWorkspace.KAWA.Wirtinger
import LeanWorkspace.KAWA.LoweredCurvature
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The Laplacian of the logarithmic trace in KAWA Theorem 3.9

The matrix convention is antiholomorphic rows and holomorphic columns.
The trace in matrix coordinates only needs to coincide with the real
smooth function on the open chart target.
-/

public section

namespace KAWA

open Complex Set Filter
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

section Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  {x : E}

private theorem bar_product {f g : E → ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (u : E) :
    wirtingerBar (fun y ↦ f y * g y) x u =
      wirtingerBar f x u * g x + f x * wirtingerBar g x u := by
  unfold wirtingerBar
  rw [fderiv_fun_mul hf hg]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- For a real-valued function, the antiholomorphic derivative of its
complexification is the complex conjugate of the holomorphic derivative. -/
theorem wirtingerBar_ofReal_eq_star {f : E → ℝ} (hf : DifferentiableAt ℝ f x) (v : E) :
    wirtingerBar (fun y ↦ (f y : ℂ)) x v =
      star (wirtinger (fun y ↦ (f y : ℂ)) x v) := by
  rw [wirtinger_eq_ofReal hf]
  change wirtingerBar (ofRealCLM ∘ f) x v = _
  rw [wirtingerBar, (ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply, star_def, smul_eq_mul,
    map_mul, map_inv₀, map_ofNat, map_sub, conj_ofReal, conj_I, neg_mul, sub_neg_eq_add]

/-- The product form avoids differentiating an inverse away from the
positive locus of the trace. -/
theorem wirtinger_log_mul_ofReal {f : E → ℝ} (hf : DifferentiableAt ℝ f x)
    (hp : 0 < f x) (v : E) :
    wirtinger (fun y ↦ (Real.log (f y) : ℂ)) x v * (f x : ℂ) =
      wirtinger (fun y ↦ (f y : ℂ)) x v := by
  rw [wirtinger_eq_ofReal (hf.log hp.ne'), wirtinger_eq_ofReal hf,
    (hf.hasFDerivAt.log hp.ne').fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
  have hne := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp

end Scalar

variable {n : ℕ}
local notation "V(" m ")" => (Fin m → ℂ)

/-- In complex coordinates the (l,k) entry of the Levi matrix of log f
involves the (k,l) product of first derivatives. Only the germ of S at z
is used. -/
theorem leviMatrix_log_of_eventuallyEq {f : V(n) → ℝ} {S : V(n) → ℂ} {z : V(n)}
    (hf : ContDiffAt ℝ 2 f z) (hp : 0 < f z)
    (hS : (fun y ↦ (f y : ℂ)) =ᶠ[𝓝 z] S) (k l : Fin n) :
    leviMatrix (fderiv ℝ (fderiv ℝ (Real.log ∘ f)) z) l k =
      wirtingerBar (fun y ↦ wirtinger S y (Pi.single k 1)) z (Pi.single l 1) / S z -
      wirtinger S z (Pi.single k 1) * star (wirtinger S z (Pi.single l 1)) / (S z)^2 := by
  let u : V(n) := Pi.single l 1
  let v : V(n) := Pi.single k 1
  let L := fun y ↦ (Real.log (f y) : ℂ)
  let D := fun y ↦ wirtinger L y v
  have hz : S z ≠ 0 := hS.eq_of_nhds ▸ Complex.ofReal_ne_zero.mpr hp.ne'
  have hdf := hf.differentiableAt (by norm_num)
  have hlog : ContDiffAt ℝ 2 (Real.log ∘ f) z := hf.log hp.ne'
  have hL : ContDiffAt ℝ 2 L z := ofRealCLM.contDiff.contDiffAt.comp z hlog
  have hD : DifferentiableAt ℝ D z := differentiableAt_wirtinger hL v
  have hdS : DifferentiableAt ℝ S z :=
    (ofRealCLM.differentiableAt.comp z hdf).congr_of_eventuallyEq hS.symm
  have hbar : wirtingerBar S z u = star (wirtinger S z u) := by
    rw [← wirtingerBar_congr hS, wirtingerBar_ofReal_eq_star hdf, wirtinger,
      hS.fderiv_eq (𝕜 := ℝ)]
    rfl
  have he : (fun y ↦ D y * S y) =ᶠ[𝓝 z] (fun y ↦ wirtinger S y v) := by
    filter_upwards [hf.eventually (by simp), hdf.continuousAt.eventually (lt_mem_nhds hp),
      hS, hS.fderiv (𝕜 := ℝ)] with y hy hy' hsy hsy'
    rw [← hsy]
    change wirtinger (fun y ↦ (Real.log (f y) : ℂ)) y v * (f y : ℂ) = _
    rw [wirtinger_log_mul_ofReal (hy.differentiableAt (by norm_num)) hy', wirtinger, hsy']
    rfl
  have hdz : D z * S z = wirtinger S z v := he.eq_of_nhds
  rw [leviMatrix_eq_wirtingerBar_wirtinger hlog l k]
  change wirtingerBar D z u =
    wirtingerBar (fun y ↦ wirtinger S y v) z u / S z -
      wirtinger S z v * star (wirtinger S z u) / (S z)^2
  rw [← wirtingerBar_congr he, bar_product hD hdS, hbar, ← hdz]
  field_simp
  ring

variable [NeZero n] {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ w : ↥(closedForms n X)}

/-- The exact two terms of the logarithmic chain rule for the relative
trace in an arbitrary holomorphic chart. -/
theorem complexLaplacian_logMetricTrace (h₀ : IsKahler w₀) (hp : IsKahler w)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) :
    let S := fun y ↦ ((metricMatrix w₀ e y)⁻¹ * metricMatrix w e y).trace
    let D := fun (k : Fin n) y ↦ wirtinger S y (Pi.single k 1)
    let G := metricMatrix w e z
    (complexLaplacian hp (logMetricTrace h₀ hp) (e.val.symm z) : ℂ) =
      (∑ k, ∑ l, G⁻¹ k l * wirtingerBar (D k) z (Pi.single l 1)) / S z -
      (∑ k, ∑ l, G⁻¹ k l * D k z * star (D l z)) / (S z)^2 := by
  intro S D G
  let f := metricTrace h₀ w ∘ e.val.symm
  have hS : (fun y ↦ (f y : ℂ)) =ᶠ[𝓝 z] S :=
    (e.val.open_target.eventually_mem hz).mono fun y hy ↦ metricTrace_apply h₀ w e hy
  have hf : ContDiffAt ℝ 2 f z := (smooth_in_chart (metricTrace h₀ w) e hz).of_le (by simp)
  have hpos : 0 < f z := metricTrace_pos h₀ hp (e.val.symm z)
  have hlog : logMetricTrace h₀ hp ∘ e.val.symm = Real.log ∘ f := rfl
  rw [complexLaplacian_coordinates hp _ e hz, hlog]
  simp only [leviMatrix_log_of_eventuallyEq hf hpos hS, D, G, mul_sub,
    Finset.sum_div, Finset.sum_sub_distrib, ← mul_div_assoc, mul_assoc]

omit [NeZero n] in
/-- The trace term before applying the logarithmic chain rule in §3.4.
No positive dimension assumption is required. -/
theorem complexLaplacian_metricTrace (h₀ : IsKahler w₀) (hp : IsKahler w)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) :
    let S := fun y ↦ ((metricMatrix w₀ e y)⁻¹ * metricMatrix w e y).trace
    let D := fun (k : Fin n) y ↦ wirtinger S y (Pi.single k 1)
    let G := metricMatrix w e z
    (complexLaplacian hp (metricTrace h₀ w) (e.val.symm z) : ℂ) =
      ∑ k, ∑ l, G⁻¹ k l * wirtingerBar (D k) z (Pi.single l 1) := by
  intro S D G
  let f := metricTrace h₀ w ∘ e.val.symm
  have hS : (fun y ↦ (f y : ℂ)) =ᶠ[𝓝 z] S :=
    (e.val.open_target.eventually_mem hz).mono fun y hy ↦ metricTrace_apply h₀ w e hy
  have hf : ContDiffAt ℝ 2 f z := (smooth_in_chart (metricTrace h₀ w) e hz).of_le (by simp)
  rw [complexLaplacian_coordinates hp _ e hz]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ congrArg (_ * ·) ?_
  refine (leviMatrix_eq_wirtingerBar_wirtinger hf l k).trans (wirtingerBar_congr ?_ _)
  filter_upwards [hS.fderiv (𝕜 := ℝ)] with y he
  unfold wirtinger
  rw [he]
  rfl

end KAWA
