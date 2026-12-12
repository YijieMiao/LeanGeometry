module

public import LeanWorkspace.KAWA.RicciContraction
import Mathlib.Tactic.Linarith

/-!
# Positivity and the spatial identities for Lemma 3.8

The formulas replace the first and second time derivatives of the potential
by the log volume ratio and the negative scalar curvature, respectively.
They require only a single time slice and do not assert time differentiability.
-/

public section
namespace KAWA

open Matrix Complex
open scoped ContDiff Manifold ComplexOrder MatrixOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w b w₀ χ : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

private theorem metricTrace_gram (hw : IsKahler w) (hb : IsKahler b) (x : X) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, A.PosDef ∧ (metricTrace hw b x : ℂ) = A.trace := by
  let e : Chart n X := ⟨chartAt (Fin n → ℂ) x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  obtain ⟨R, hR, h⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp
    (metricMatrix_posDef hw e hz).inv.isStrictlyPositive
  refine ⟨_, hR.posDef_star_left_conjugate_iff.mpr (metricMatrix_posDef hb e hz), ?_⟩
  have ht := metricTrace_apply hw b e hz
  rw [e.val.left_inv hx] at ht
  rw [ht, trace_mul_cycle (star R), ← h]

/-- Nonnegativity also covers dimension zero. -/
theorem metricTrace_nonneg (hw : IsKahler w) (hb : IsKahler b) (x : X) :
    0 ≤ metricTrace hw b x := by
  obtain ⟨A, hA, he⟩ := metricTrace_gram hw hb x
  have h := hA.posSemidef.trace_nonneg
  rw [← he] at h
  exact (Complex.nonneg_iff.mp h).1

/-- The relative trace is strictly positive in every positive dimension. -/
theorem metricTrace_pos [NeZero n] (hw : IsKahler w) (hb : IsKahler b) (x : X) :
    0 < metricTrace hw b x := by
  obtain ⟨A, hA, he⟩ := metricTrace_gram hw hb x
  have h := hA.trace_pos
  rw [← he] at h
  exact (Complex.pos_iff.mp h).1

/-- Constant functions have vanishing complex Laplacian. -/
theorem complexLaplacian_const (hw : IsKahler w) (c : ℝ) :
    complexLaplacian hw (ContMDiffMap.const c) = 0 := by
  have hd : ddC n X (ContMDiffMap.const c) = 0 := by
    apply closedForm_ext
    intro e z hz
    rw [ddC_apply _ e hz]
    change extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ (Function.const (Fin n → ℂ) c) y)) z = 0
    simp [fderiv_const, extDeriv]
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rw [complexLaplacian_eq_trace, hd, map_zero]

private theorem slice_trace (hp : IsKahler b) (φ : FunR) (t : ℝ)
    (he : b = w₀ + t • χ + ddC n X φ) (x : X) :
    metricTrace hp w₀ x + t * metricTrace hp χ x + complexLaplacian hp φ x = (n : ℝ) := by
  have h := congrArg (metricTrace hp) he.symm
  rw [map_add, map_add, map_smul] at h
  exact (congrArg (fun f : FunR ↦ f x) h).trans (metricTrace_self hp x)

private theorem slice_log (hp : IsKahler b) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (x : X) :
    complexLaplacian hp (volumeLogRatio (kahlerVolume b hp) Ω) x =
      -metricTrace hp χ x - scalarCurvature b hp x := by
  rw [complexLaplacian_eq_trace, ← ricciVolume_sub, hχ]
  have h := map_sub (metricTrace hp) (-χ) (ricciVolume (kahlerVolume b hp))
  rw [map_neg (metricTrace hp) χ] at h
  exact congrArg (fun f : FunR ↦ f x) h

/-- Spatial trace computation for t φ̇ − φ − nt, after replacing φ̇ by the
log volume ratio and its time derivative by −R. -/
theorem heat_first (hp : IsKahler b) (φ : FunR) (t : ℝ)
    (he : b = w₀ + t • χ + ddC n X φ) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (x : X) :
    t * (-scalarCurvature b hp x) - (n : ℝ) -
      complexLaplacian hp (t • volumeLogRatio (kahlerVolume b hp) Ω - φ) x =
      -metricTrace hp w₀ x := by
  rw [map_sub, map_smul]
  change _ - (t * complexLaplacian hp (volumeLogRatio (kahlerVolume b hp) Ω) x -
      complexLaplacian hp φ x) = _
  rw [slice_log hp Ω hχ]
  linarith only [slice_trace hp φ t he x]

/-- Spatial trace computation for (S − t) φ̇ + φ + nt with arbitrary real S. -/
theorem heat_second (hp : IsKahler b) (φ : FunR) (t : ℝ)
    (he : b = w₀ + t • χ + ddC n X φ) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (S : ℝ) (x : X) :
    (S - t) * (-scalarCurvature b hp x) + (n : ℝ) -
      complexLaplacian hp ((S - t) • volumeLogRatio (kahlerVolume b hp) Ω + φ) x =
      metricTrace hp (w₀ + S • χ) x := by
  rw [map_add, map_smul, map_add, map_smul]
  change _ - ((S - t) * complexLaplacian hp (volumeLogRatio (kahlerVolume b hp) Ω) x +
      complexLaplacian hp φ x) = metricTrace hp w₀ x + S * metricTrace hp χ x
  rw [slice_log hp Ω hχ]
  linarith only [slice_trace hp φ t he x]

end KAWA
