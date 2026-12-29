module

public import YContact
public import YClosure
public import YPrecompact
public import YWeakLimit

/-! # Uniform limits along the Calabi path -/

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

private theorem moving_density (hp : IsKahler p) (F : FunR) (s k : ℕ → ℝ) (u : ℕ → FunR)
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = k i * Real.exp (s i * F x))
    {r b : ℝ} (hr : Tendsto s atTop (𝓝 r)) (hb : Tendsto k atTop (𝓝 b))
    (x : X) (v : ℕ → X) (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun i ↦ relativeDet hp (p + ddC n X (u i)) (v i)) atTop
      (𝓝 (b * Real.exp (r * F x))) := by
  simp_rw [he]
  exact hb.mul (hr.mul ((F.contMDiff.continuous.tendsto x).comp hv)).rexp

/-- A smooth uniform limit solves the equation. No convergence of derivatives,
choice of base point, or limit for the multipliers is assumed. -/
theorem path_smooth_limit [NeZero n] [ConnectedSpace X]
    (hp : IsKahler p) (F : FunR) (s k : ℕ → ℝ) (u : ℕ → FunR)
    (hs : ∀ i, s i ∈ Icc (0:ℝ) 1) (hk : ∀ i, 0 < k i)
    (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = k i * Real.exp (s i * F x))
    {r : ℝ} (hr : Tendsto s atTop (𝓝 r))
    (g : FunR) (ht : TendstoUniformly (fun i ↦ ⇑(u i)) g atTop) :
    ∃ b : ℝ, 0 < b ∧ Tendsto k atTop (𝓝 b) ∧
      IsKahler (p + ddC n X g) ∧ ∀ x, relativeDet hp (p + ddC n X g) x =
        b * Real.exp (r * F x) := by
  obtain ⟨C,hC,H⟩ := path_matrix_equivalence hp F
  obtain ⟨b,hb,hbk,hm⟩ := path_scale hp F s k u hs hr he
  refine ⟨b,hb,hbk,smooth_uniform_solution hp u g ht hq C⁻¹ (inv_pos.mpr hC) ?_
    (fun x ↦ b * Real.exp (r * F x)) ?_ hm (moving_density hp F s k u he hr hbk)⟩
  · intro i e z hz
    exact (H _ (hs i) _ (hk i) _ _ (hq i) rfl (he i) e z hz).1
  exact continuous_const.mul (continuous_const.mul F.contMDiff.continuous).rexp

/-- A continuous subsequential limit satisfies all smooth upper tests, with a
uniformly positive lower bound on the tested Hermitian form. The conclusion
makes no assertion of smoothness or of lower-test stability. -/
theorem path_upper_limit [NeZero n] [ConnectedSpace X]
    (hp : IsKahler p) (F : FunR) (x₀ : X) (s k : ℕ → ℝ) (u : ℕ → FunR)
    (hs : ∀ i, s i ∈ Icc (0:ℝ) 1) (hk : ∀ i, 0 < k i)
    (hu : ∀ i, u i x₀ = 0) (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = k i * Real.exp (s i * F x))
    {r : ℝ} (hr : Tendsto s atTop (𝓝 r)) :
    ∃ (b δ : ℝ) (f : X → ℝ) (φ : ℕ → ℕ), 0 < b ∧ 0 < δ ∧ Tendsto k atTop (𝓝 b) ∧
      (∫ x, b * Real.exp (r * F x) ∂μ(hp)) = (∫ _ : X, (1:ℝ) ∂μ(hp)) ∧
      Continuous f ∧ StrictMono φ ∧ f x₀ = 0 ∧
      TendstoUniformly (fun i ↦ ⇑(u (φ i))) f atTop ∧
      ∀ (g : FunR) (x : X), IsLocalMax (fun y ↦ f y - g y) x →
        b * Real.exp (r * F x) ≤ relativeDet hp (p + ddC n X g) x ∧
        δ • metricMatrix p (achart V x) (chartAt V x x) ≤
          metricMatrix (p + ddC n X g) (achart V x) (chartAt V x x) := by
  obtain ⟨C,hC,H⟩ := path_matrix_equivalence hp F
  obtain ⟨b,hb,hbk,hm⟩ := path_scale hp F s k u hs hr he
  obtain ⟨f,φ,hf,hφ,hx,ht⟩ := path_subsequence hp F x₀ s k u hs hk hu hq he
  refine ⟨b,C⁻¹,f,φ,hb,inv_pos.mpr hC,hbk,hm,hf,hφ,hx,ht,?_⟩
  refine uniform_upper hp (fun i ↦ u (φ i)) f hf ht (fun i ↦ hq (φ i)) _ ?_
    (fun x ↦ b * Real.exp (r * F x)) ?_
  · intro i e z hz
    exact (H _ (hs (φ i)) _ (hk (φ i)) _ _ (hq (φ i)) rfl (he (φ i)) e z hz).1
  exact moving_density hp F (s ∘ φ) (k ∘ φ) (u ∘ φ) (fun i ↦ he (φ i))
    (hr.comp hφ.tendsto_atTop) (hbk.comp hφ.tendsto_atTop)

end KAWA.Yau
