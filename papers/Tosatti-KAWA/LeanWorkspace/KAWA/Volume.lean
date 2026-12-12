module

public import LeanWorkspace.KAWA.ChartJacobian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# KAWA §2.2. Positive smooth volume densities

The frame in a holomorphic chart is the ordered product of i dzⱼ ∧ d z̄ⱼ.
We store its coefficient on the target. Values elsewhere are fixed to zero.
The overlap law is the squared modulus of the complex determinant.
-/

public section

namespace KAWA

open Set Filter
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]

/-- Positive volumes expressed in the holomorphic chart frames of §2.2. -/
structure PositiveVolume (n : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace V(n) X] where
  density : Chart n X → V(n) → ℝ
  off : ∀ e z, z ∉ e.val.target → density e z = 0
  positive : ∀ e z, z ∈ e.val.target → 0 < density e z
  smooth : ∀ e z, z ∈ e.val.target → ContDiffAt ℝ ∞ (density e) z
  change : ∀ e f z, z ∈ e.val.target → e.val.symm z ∈ f.val.source →
    density e z = Complex.normSq (chartJac e f z) * density f (f.val (e.val.symm z))

theorem volume_ext (Ω Θ : PositiveVolume n X)
    (h : ∀ e z, z ∈ e.val.target → Ω.density e z = Θ.density e z) : Ω = Θ := by
  have he : Ω.density = Θ.density := by
    funext e z
    by_cases hz : z ∈ e.val.target
    · exact h e z hz
    · rw [Ω.off e z hz, Θ.off e z hz]
  cases Ω
  cases Θ
  congr

theorem volume_log_smooth (Ω : PositiveVolume n X) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    ContDiffAt ℝ ∞ (Real.log ∘ Ω.density e) z :=
  (Ω.smooth e z hz).log (Ω.positive e z hz).ne'

variable [IsManifold 𝓘(ℂ, V(n)) ω X]

theorem volume_log_change (Ω : PositiveVolume n X) (e f : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) :
    Real.log (Ω.density e z) =
      Real.log (Complex.normSq (chartJac e f z)) +
      Real.log (Ω.density f (f.val (e.val.symm z))) := by
  rw [Ω.change e f z hz hx]
  exact Real.log_mul (Complex.normSq_pos.mpr (chartJac_ne_zero e f hz hx)).ne'
    (Ω.positive f _ (f.val.map_source hx)).ne'

/-- Subtraction of the log densities cancels the overlap cocycle. -/
@[expose] noncomputable def logDensityDiff (Ω Θ : PositiveVolume n X) (x : X) : ℝ :=
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  Real.log (Ω.density e (e.val x)) - Real.log (Θ.density e (e.val x))

theorem logDensityDiff_chart (Ω Θ : PositiveVolume n X) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    logDensityDiff Ω Θ (e.val.symm z) =
      Real.log (Ω.density e z) - Real.log (Θ.density e z) := by
  let f : Chart n X := ⟨chartAt V(n) (e.val.symm z), chart_mem_atlas _ _⟩
  have hx : e.val.symm z ∈ f.val.source := mem_chart_source _ _
  rw [volume_log_change Ω e f hz hx, volume_log_change Θ e f hz hx, add_sub_add_left_eq_sub]
  rfl

/-- The global smooth logarithm of the ratio, in numerator-first order. -/
@[expose] noncomputable def volumeLogRatio (Ω Θ : PositiveVolume n X) :
    C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯ := by
  refine ⟨logDensityDiff Ω Θ, fun x ↦ ?_⟩
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  have hx : e.val x ∈ e.val.target := e.val.map_source (mem_chart_source _ _)
  change ContDiffAt ℝ ∞ (logDensityDiff Ω Θ ∘ e.val.symm) (e.val x)
  apply ((volume_log_smooth Ω e hx).sub (volume_log_smooth Θ e hx)).congr_of_eventuallyEq
  exact (e.val.open_target.eventually_mem hx).mono fun _ hy ↦ logDensityDiff_chart Ω Θ e hy

theorem volumeLogRatio_chart (Ω Θ : PositiveVolume n X) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    volumeLogRatio Ω Θ (e.val.symm z) = Real.log (Ω.density e z / Θ.density e z) := by
  rw [Real.log_div (Ω.positive e z hz).ne' (Θ.positive e z hz).ne']
  exact logDensityDiff_chart Ω Θ e hz

/-- Multiply the volume by exp φ, without choosing a trivialization. -/
@[expose] noncomputable def scaleVolume (Ω : PositiveVolume n X)
    (φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯) : PositiveVolume n X where
  density e z := Real.exp (φ (e.val.symm z)) * Ω.density e z
  off e z hz := by rw [Ω.off e z hz, mul_zero]
  positive e z hz := mul_pos (Real.exp_pos _) (Ω.positive e z hz)
  smooth e z hz := (smooth_in_chart φ e hz).exp.mul (Ω.smooth e z hz)
  change e f z hz hx := by rw [f.val.left_inv hx, Ω.change e f z hz hx, mul_left_comm]

theorem scaleVolume_logRatio (Ω Θ : PositiveVolume n X) :
    scaleVolume Θ (volumeLogRatio Ω Θ) = Ω := by
  apply volume_ext
  intro e z hz
  change Real.exp (volumeLogRatio Ω Θ (e.val.symm z)) * Θ.density e z = _
  rw [volumeLogRatio_chart Ω Θ e hz,
    Real.exp_log (div_pos (Ω.positive e z hz) (Θ.positive e z hz)),
    div_mul_cancel₀ _ (Θ.positive e z hz).ne']

theorem volumeLogRatio_scale (Ω : PositiveVolume n X)
    (φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯) :
    volumeLogRatio (scaleVolume Ω φ) Ω = φ := by
  ext x
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have h := volumeLogRatio_chart (scaleVolume Ω φ) Ω e hz
  simp only [scaleVolume, e.val.left_inv hx, mul_div_cancel_right₀ _ (Ω.positive e _ hz).ne',
    Real.log_exp] at h
  exact h

end KAWA
