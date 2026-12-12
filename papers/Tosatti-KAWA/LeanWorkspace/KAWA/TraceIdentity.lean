module

public import LeanWorkspace.KAWA.TraceEvolution

/-! # The exact tensor square for the geometric trace, KAWA pp. 21–22 -/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "M(" m ")" => Matrix (Fin m) (Fin m) ℂ
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ}

open scoped ComplexOrder MatrixOrder
variable {χ : ↥(closedForms n X)} {ε S : ℝ} {u : X → ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯

theorem relative_trace_square_identity [NeZero n] (h₀ : IsKahler w₀) (hb : IsKahler b) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    let H := metricMatrix w₀ e z
    let G := metricMatrix b e z
    let A := relativeMetricDerivative w₀ b e z
    let S := metricTrace h₀ b
    let D := fun k ↦ partialCoeffs (fderiv ℝ (S ∘ e.val.symm) z) k
    traceTensorSquare H G A -
        (gradientNormSq hb S (e.val.symm z) / S (e.val.symm z) : ℝ) =
      traceTensorSquare H G (fun k ↦ A k - (D k / S (e.val.symm z)) • G) := by
  intro H G A S D
  have hf : DifferentiableAt ℝ (S ∘ e.val.symm) z :=
    (smooth_in_chart S e hz).differentiableAt (by simp)
  have he : (fun y ↦ ((S ∘ e.val.symm) y : ℂ)) =ᶠ[𝓝 z]
      (fun y ↦ ((metricMatrix w₀ e y)⁻¹ * metricMatrix b e y).trace) :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ metricTrace_apply h₀ b e hy
  have hd (k : Fin n) : D k = (H⁻¹ * A k).trace := by
    unfold D H A
    rw [partialCoeffs_eq_wirtinger hf, ← wirtinger_relative_trace h₀ hb e hz k,
      wirtinger, he.fderiv_eq (𝕜 := ℝ)]
    rfl
  have hg := gradient_relative_trace h₀ hb e hz
  simp only [wirtinger_relative_trace h₀ hb e hz] at hg
  simp only [hd]
  unfold S
  rw [Complex.ofReal_div,hg,metricTrace_apply h₀ b e hz]
  exact (trace_square_identity (metricMatrix_posDef h₀ e hz) (metricMatrix_posDef hb e hz) A).symm

end KAWA
