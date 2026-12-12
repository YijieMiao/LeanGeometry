module

public import LeanWorkspace.KAWA.TraceContraction
public import LeanWorkspace.KAWA.TraceDerivatives
public import LeanWorkspace.KAWA.TraceSquare
public import LeanWorkspace.KAWA.LogTraceLaplacian
public import LeanWorkspace.KAWA.MetricGradient
import Mathlib.Tactic.Ring

/-! # The spatial terms of the trace evolution in KAWA §3.4 -/

public section
namespace KAWA
open Matrix Complex
open scoped ComplexOrder
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "M(" m ")" => Matrix (Fin m) (Fin m) ℂ
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ}

/-- The two definitions of the (1,0) part of a real differential agree. -/
theorem partialCoeffs_eq_wirtinger {f : V(n) → ℝ} {z : V(n)}
    (hf : DifferentiableAt ℝ f z) (k : Fin n) :
    partialCoeffs (fderiv ℝ f z) k =
      wirtinger (fun y ↦ (f y : ℂ)) z (Pi.single k 1) := by
  rw [wirtinger_eq_ofReal hf, smul_eq_mul, smul_eq_mul, ← div_eq_inv_mul]
  apply Complex.ext <;>
    simp only [partialCoeffs, holomorphicPart, LinearMap.coe_mk, AddHom.coe_mk,
      div_ofNat_re, div_ofNat_im, sub_re, sub_im, I_mul_re, I_mul_im, ofReal_re, ofReal_im] <;>
    ring

/-- Laplacian of the trace in every chart, with no normalization at the point. -/
theorem relative_trace_laplacian (h₀ : IsKahler w₀) (hb : IsKahler b) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    let H := metricMatrix w₀ e z
    let G := metricMatrix b e z
    let A := relativeMetricDerivative w₀ b e z
    (complexLaplacian hb (metricTrace h₀ b) (e.val.symm z) : ℂ) =
      traceTensorSquare H G A - (metricTrace h₀ (ricciForm b hb) (e.val.symm z) : ℂ) +
        ∑ k, ∑ l, G⁻¹ k l * (H⁻¹ * G * H⁻¹ * loweredCurvature w₀ e z k l).trace := by
  intro H G A
  rw [complexLaplacian_metricTrace h₀ hb e hz, ← contraction_trace_ricci h₀ hb e hz]
  simp only [wirtingerBar_wirtinger_relative_trace h₀ hb e hz, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, traceTensorSquare, H, G, A]

theorem gradient_relative_trace (h₀ : IsKahler w₀) (hb : IsKahler b) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    let S := fun y ↦ ((metricMatrix w₀ e y)⁻¹ * metricMatrix b e y).trace
    let D := fun k ↦ wirtinger S z (Pi.single k 1)
    (gradientNormSq hb (metricTrace h₀ b) (e.val.symm z) : ℂ) =
      ∑ k, ∑ l, (metricMatrix b e z)⁻¹ k l * D k * star (D l) := by
  intro S D
  let f := metricTrace h₀ b ∘ e.val.symm
  have hf : DifferentiableAt ℝ f z :=
    (smooth_in_chart (metricTrace h₀ b) e hz).differentiableAt (by simp)
  have he : (fun y ↦ (f y : ℂ)) =ᶠ[𝓝 z] S :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ metricTrace_apply h₀ b e hy
  have hd (k : Fin n) : partialCoeffs (fderiv ℝ f z) k = D k := by
    rw [partialCoeffs_eq_wirtinger hf, wirtinger, he.fderiv_eq (𝕜 := ℝ)]
    rfl
  rw [gradientNormSq_coordinates hb _ e hz]
  exact congrArg (fun d : V(n) ↦ ∑ k, ∑ l, (metricMatrix b e z)⁻¹ k l * d k * star (d l))
    (funext hd)

theorem relative_trace_gradient_le [NeZero n] (h₀ : IsKahler w₀) (hb : IsKahler b)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) :
    gradientNormSq hb (metricTrace h₀ b) (e.val.symm z) / metricTrace h₀ b (e.val.symm z) ≤
      (traceTensorSquare (metricMatrix w₀ e z) (metricMatrix b e z)
        (relativeMetricDerivative w₀ b e z)).re := by
  have hg := gradient_relative_trace h₀ hb e hz
  simp only [wirtinger_relative_trace h₀ hb e hz] at hg
  have h := trace_square_nonneg (metricMatrix_posDef h₀ e hz) (metricMatrix_posDef hb e hz)
    (relativeMetricDerivative w₀ b e z)
  rw [← hg, ← metricTrace_apply h₀ b e hz, ← Complex.ofReal_div] at h
  exact (Complex.le_def.mp (sub_nonneg.mp h)).1

/-- Full chain rule, with the gradient measured by the current metric. -/
theorem relative_log_trace_laplacian [NeZero n] (h₀ : IsKahler w₀) (hb : IsKahler b) (x : X) :
    complexLaplacian hb (logMetricTrace h₀ hb) x =
      complexLaplacian hb (metricTrace h₀ b) x / metricTrace h₀ b x -
        gradientNormSq hb (metricTrace h₀ b) x / (metricTrace h₀ b x)^2 := by
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  apply Complex.ofReal_injective
  rw [← e.val.left_inv hx, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div,
    Complex.ofReal_pow, complexLaplacian_logMetricTrace h₀ hb e hz,
    complexLaplacian_metricTrace h₀ hb e hz, gradient_relative_trace h₀ hb e hz,
    metricTrace_apply h₀ b e hz]

end KAWA
