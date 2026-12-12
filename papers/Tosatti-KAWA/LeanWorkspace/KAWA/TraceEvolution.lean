module

public import LeanWorkspace.KAWA.TraceSpatial
public import LeanWorkspace.KAWA.TraceTime
public import LeanWorkspace.KAWA.BackgroundCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Evolution of the trace along the Kähler–Ricci flow, KAWA (3.23) and (3.24) -/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "M(" m ")" => Matrix (Fin m) (Fin m) ℂ
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ}

/-- A bound for every comparison metric. Only the background determines the constant. -/
theorem trace_laplacian_lower (h₀ : IsKahler w₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ∃ (e : Chart n X) (z : V(n)),
      z ∈ e.val.target ∧ e.val.symm z = x ∧
      ∀ (b : ↥(closedForms n X)) (hb : IsKahler b),
        (traceTensorSquare (metricMatrix w₀ e z) (metricMatrix b e z)
          (relativeMetricDerivative w₀ b e z)).re - metricTrace h₀ (ricciForm b hb) x -
            C * metricTrace h₀ b x * metricTrace hb w₀ x ≤
              complexLaplacian hb (metricTrace h₀ b) x := by
  obtain ⟨C,hC,H⟩ := background_curvature_bound h₀
  refine ⟨C,hC,fun x ↦ ?_⟩
  obtain ⟨e,z,hz,rfl,h⟩ := H x
  refine ⟨e,z,hz,rfl,?_⟩
  intro b hb
  have hB := h _ (metricMatrix_posDef hb e hz)
  dsimp only at hB
  rw [← metricTrace_apply h₀ b e hz, ← metricTrace_apply hb w₀ e hz,
    Complex.ofReal_re, Complex.ofReal_re] at hB
  have he := congrArg Complex.re (relative_trace_laplacian h₀ hb e hz)
  simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re] at he
  linarith only [he,hB]

/-- The negative square is retained in (3.23), also at the initial time from the right. -/
theorem trace_heat (h₀ : IsKahler w₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ∃ (e : Chart n X) (z : V(n)),
      z ∈ e.val.target ∧ e.val.symm z = x ∧
      ∀ (T : ℝ) (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
        ∀ t (ht : t ∈ Ico 0 T),
          let hp := hw.2.2.choose t ht
          derivWithin (fun s ↦ metricTrace h₀ (w s) x) (Ico 0 T) t -
            complexLaplacian hp (metricTrace h₀ (w t)) x ≤
              C * metricTrace h₀ (w t) x * metricTrace hp w₀ x -
              (traceTensorSquare (metricMatrix w₀ e z) (metricMatrix (w t) e z)
                (relativeMetricDerivative w₀ (w t) e z)).re := by
  obtain ⟨C,hC,H⟩ := trace_laplacian_lower h₀
  refine ⟨C,hC,fun x ↦ ?_⟩
  obtain ⟨e,z,hz,hx,h⟩ := H x
  refine ⟨e,z,hz,hx,?_⟩
  intro T w hw t ht hp
  rw [(hw.hasDerivWithinAt_trace h₀ ht hp _).derivWithin (uniqueDiffOn_Ico 0 T t ht)]
  linarith only [h _ hp]

private theorem cancel_gradient {S Q R F E L C : ℝ} (hS : 0 < S)
    (hL : E - R - C * S * Q ≤ L) (hg : F / S ≤ E) :
    -R / S - (L / S - F / S^2) ≤ C * Q := by
  calc
    _ = (-R - L + F / S) / S := by ring
    _ ≤ _ := (div_le_iff₀ hS).mpr (by linarith only [hL,hg])

/-- The logarithmic trace inequality (3.24), uniform in the solution and its lifetime. -/
theorem log_trace_heat [NeZero n] (h₀ : IsKahler w₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
      ∀ t (ht : t ∈ Ioo 0 T), ∀ x : X,
        let hp := hw.2.2.choose t ⟨ht.1.le, ht.2⟩
        deriv (fun s ↦ Real.log (metricTrace h₀ (w s) x)) t -
          complexLaplacian hp (logMetricTrace h₀ hp) x ≤ C * metricTrace hp w₀ x := by
  obtain ⟨C,hC,H⟩ := trace_laplacian_lower h₀
  refine ⟨C,hC,?_⟩
  intro T w hw t ht x hp
  obtain ⟨e,z,hz,rfl,h⟩ := H x
  rw [hw.deriv_log_trace h₀ ht hp _, relative_log_trace_laplacian]
  exact cancel_gradient (metricTrace_pos h₀ hp _) (h _ hp)
    (relative_trace_gradient_le h₀ hp e hz)

end KAWA
