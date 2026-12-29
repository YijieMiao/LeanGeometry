module

public import YCZero
public import YEquicont
public import YCompact

/-! # Uniform convergence along a subsequence of solutions of the Calabi path -/

public section
noncomputable section
namespace KAWA.Yau
open KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

open DifferentialGeometry.Analysis.Heat.Kernel
attribute [local instance] realEuclideanModel_finrank_ne_zero

/-- The heat regularization error only requires a bound on the Laplacian. -/
theorem equicontinuous_of_trace [NeZero n] (hp : IsKahler p) (u : ℕ → FunR)
    (C D : ℝ) (hb : ∀ i x, |u i x| ≤ C)
    (hd : ∀ i x, |metricTrace hp (ddC n X (u i)) x| ≤ D) :
    Equicontinuous (fun i ↦ (u i : X → ℝ)) := by
  apply equicontinuous_of_kernel hp u C hb
  intro ε hε
  let T := ε/(2*(|D|+1))
  have ht : 0 < T := by unfold T; positivity
  have hε' : 2 * D * T ≤ ε := by
    have h : D ≤ |D| + 1 := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h zero_le_two) ht.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  let K := heatKernel (realMetric hp) T
  have hc : Continuous K.uncurry := (continuousOn_heatKernel (realMetric hp)).comp_continuous
    (continuous_const.prodMk continuous_id) (fun z ↦ ⟨ht, mem_univ z⟩)
  refine ⟨K,hc,?_⟩
  intro i x
  have hlo := smoothed_lower hp (u i) (A := D) (fun y ↦ (abs_le.mp (hd i y)).1) ht x
  have hneg (y : X) : -D ≤ metricTrace hp (ddC n X (-u i)) y := by
    rw [map_neg, map_neg]
    exact neg_le_neg (abs_le.mp (hd i y)).2
  have hhi := smoothed_lower hp (-u i) hneg ht x
  change -u i x - 2 * D * T ≤ ∫ y, K x y * -u i y ∂μ(hp) at hhi
  simp_rw [mul_neg, integral_neg] at hhi
  change u i x - 2 * D * T ≤ ∫ y, K x y * u i y ∂μ(hp) at hlo
  exact abs_le.mpr ⟨by linarith only [hhi,hε'],by linarith only [hlo,hε']⟩

/-- No convergence of the parameters, constants, functions, or their
derivatives is needed for uniform subsequential compactness. -/
theorem path_subsequence [NeZero n] [ConnectedSpace X]
    (hp : IsKahler p) (F : FunR) (x₀ : X) (s k : ℕ → ℝ) (u : ℕ → FunR)
    (hs : ∀ i, s i ∈ Icc (0:ℝ) 1) (hk : ∀ i, 0 < k i)
    (hu : ∀ i, u i x₀ = 0) (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = k i * Real.exp (s i * F x)) :
    ∃ (f : X → ℝ) (φ : ℕ → ℕ), Continuous f ∧ StrictMono φ ∧ f x₀ = 0 ∧
      TendstoUniformly (fun i ↦ ⇑(u (φ i))) f atTop := by
  obtain ⟨O,hO⟩ := path_oscillation hp F
  obtain ⟨C,hC,h⟩ := path_equivalence hp F
  have hb (i : ℕ) (x : X) : |u i x| ≤ O := by
    have ho := hO _ (hs i) _ (hk i) _ _ (hq i) rfl (he i)
    have hl := ho x₀ x
    have hh := ho x x₀
    rw [hu] at hl hh
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hh]⟩
  have hd (i : ℕ) (x : X) : |metricTrace hp (ddC n X (u i)) x| ≤ C + n := by
    have hh := ((h _ (hs i) _ (hk i) _ _ (hq i) rfl (he i)).1 x).1
    have hl := metricTrace_nonneg hp (hq i) x
    rw [map_add] at hh hl
    change metricTrace hp p x + metricTrace hp (ddC n X (u i)) x ≤ C at hh
    change 0 ≤ metricTrace hp p x + metricTrace hp (ddC n X (u i)) x at hl
    rw [metricTrace_self] at hh hl
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith only [hl,hC], by linarith only [hh,hn]⟩
  obtain ⟨f,φ,hf,hφ,ht⟩ := subseq_of_equicontinuous (fun i ↦ ⇑(u i))
    (fun i ↦ (u i).contMDiff.continuous)
    (equicontinuous_of_trace hp u O (C+n) hb hd) O hb
  exact ⟨f,φ,hf,hφ,tendsto_nhds_unique ((ht.tendsto_at x₀).congr
    (fun i ↦ hu (φ i))) tendsto_const_nhds,ht⟩

end KAWA.Yau
