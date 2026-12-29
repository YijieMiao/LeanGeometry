module

public import CTRegularConvolution
import Mathlib.Tactic.Positivity

/-!
# One regularizing sequence for a positive closed (1,1) current

On each relatively compact part of a complex chart the same smooth forms
work for every test, coefficient, and constant lower bound. The conclusion
is local. It does not claim preservation of a global cohomology class or of
the analytic singularity set in Collins–Tosatti, arXiv:1304.5216v5, Theorem 2.2.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric TopologicalSpace MeasureTheory
open scoped ContDiff Distributions

namespace KAWA.LocalRegularization.PositiveCurrent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  {Ω : Opens E} {J : E →ₗ[ℝ] E} (T : PositiveCurrent Ω J)
local notation "W" => (E [⋀^Fin 2]→L[ℝ] ℝ)

/-- A pointwise bound in one fixed direction follows from its distributional
version by testing against the translated normalized bump. -/
theorem le_regularize (χ : 𝓓(Ω, ℝ)) (hχ : ∀ y, 0 ≤ χ y)
    (b : ContDiffBump (0 : E)) (x : E) (h : ∀ y ∈ closedBall x b.rOut, χ y = 1)
    (v : E) (c : ℝ)
    (hc : ∀ φ : 𝓓(Ω, ℝ), (∀ y, 0 ≤ φ y) → c * (∫ y, φ y ∂μ) ≤ T.act φ ![v, J v]) :
    c ≤ T.regularize μ χ b x ![v, J v] := by
  have hcut := cut_eq_of_eq_one χ (bumpTest μ b x) (by rwa [tsupport_bumpTest])
  have heq : (∫ y, cut χ (bumpTest μ b x) y ∂μ) = 1 := by
    rw [hcut]
    exact (integral_sub_left_eq_self (b.normed μ) μ x).trans b.integral_normed
  have hle := hc (cut χ (bumpTest μ b x)) (fun y ↦ mul_nonneg (hχ y) (b.nonneg_normed _))
  rw [heq, mul_one] at hle
  exact hle

/-- Simultaneous smooth local regularization in arbitrary dimension. Closedness and
lower bounds hold at every scale on the chosen compact set, including its boundary. -/
theorem exists_regularization (hT : T.IsClosed) {K : Set E} (hK : IsCompact K) (hΩ : K ⊆ Ω) :
    ∃ F : ℕ → E → W,
      (∀ i, ContDiff ℝ ∞ (F i)) ∧
      (∀ i x v w, F i x ![J v, J w] = F i x ![v, w]) ∧
      (∀ i x v, 0 ≤ F i x ![v, J v]) ∧
      (∀ i, ∀ x ∈ K, extDeriv (F i) x = 0) ∧
      (∀ v c, (∀ φ : 𝓓(Ω, ℝ), (∀ y, 0 ≤ φ y) →
        c * (∫ y, φ y ∂μ) ≤ T.act φ ![v, J v]) →
        ∀ i, ∀ x ∈ K, c ≤ F i x ![v, J v]) ∧
      ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ K → ∀ z : Fin 2 → E,
        Tendsto (fun i ↦ ∫ x, φ x * F i x z ∂μ) atTop (𝓝 (T.act φ z)) := by
  obtain ⟨χ, δ, hδ, hχ, hχ₁⟩ := exists_cutoff hK hΩ
  let r (i : ℕ) := min δ (1 / ((i : ℝ) + 1))
  have hr (i : ℕ) : 0 < r i := lt_min hδ (by positivity)
  let b (i : ℕ) : ContDiffBump (0 : E) :=
    ⟨r i / 2, r i, half_pos (hr i), half_lt_self (hr i)⟩
  have hb : Tendsto (fun i ↦ (b i).rOut) atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i ↦ (hr i).le) (fun _ ↦ min_le_right _ _)
  have hball (i : ℕ) (x : E) (hx : x ∈ K) : ∀ y ∈ closedBall x (b i).rOut, χ y = 1 :=
    fun y hy ↦ hχ₁ y (closedBall_subset_cthickening hx δ
      (closedBall_subset_closedBall (show r i ≤ δ from min_le_left _ _) hy))
  refine ⟨fun i ↦ T.regularize μ χ (b i), fun i ↦ T.contDiff_regularize μ χ hχ (b i),
    fun i ↦ T.regularize_invariant μ χ (b i), fun i ↦ T.regularize_nonneg μ χ hχ (b i),
    fun i x hx ↦ T.extDeriv_regularize μ hT χ hχ (b i) x (hball i x hx),
    fun v c hc i x hx ↦ T.le_regularize μ χ hχ (b i) x (hball i x hx) v c hc,
    fun φ hφ z ↦ T.tendsto_regularize μ χ hχ hb φ ?_ z⟩
  exact fun y hy ↦ hχ₁ y (self_subset_cthickening K (hφ hy))

end KAWA.LocalRegularization.PositiveCurrent
