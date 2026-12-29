module

public import YBelow
public import YStability
public import YPositive

/-! # Both smooth contact inequalities on a common subsequential limit -/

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

/-- Use a quartic perturbation for a possibly non-strict lower test. -/
theorem uniform_lower (hp : IsKahler p) (u : ℕ → FunR) (f : X → ℝ) (hf : Continuous f)
    (ht : TendstoUniformly (fun i ↦ ⇑(u i)) f atTop)
    (D : X → ℝ)
    (hd : ∀ x (v : ℕ → X), Tendsto v atTop (𝓝 x) →
      Tendsto (fun i ↦ relativeDet hp (p + ddC n X (u i)) (v i)) atTop (𝓝 (D x)))
    (g : FunR) (x : X) (hx : IsLocalMin (fun y ↦ f y - g y) x)
    (hpos : (metricMatrix (p + ddC n X g) (achart V x) (chartAt V x x)).PosDef) :
    relativeDet hp (p + ddC n X g) x ≤ D x := by
  obtain ⟨w,hw,hn,hm⟩ := flat_minimum (n := n) x
  have hh : ∀ᶠ y in 𝓝[≠] x, (g-w) y - f y < (g-w) x - f x := by
    have hloc : ∀ᶠ y in 𝓝 x, f x - g x ≤ f y - g y := hx
    filter_upwards [hn, hloc.filter_mono nhdsWithin_le_nhds] with y hy h
    change g y - w y - f y < g x - w x - f x
    linarith only [hw,hy,h]
  have he : metricMatrix (p + ddC n X (g-w)) (achart V x) (chartAt V x x) =
      metricMatrix (p + ddC n X g) (achart V x) (chartAt V x x) := by
    rw [sub_eq_add_neg,← neg_one_smul ℝ w,map_add,map_smul,metricMatrix_add,
      metricMatrix_add (ddC n X g),metricMatrix_smul,hm,smul_zero,add_zero,metricMatrix_add p]
  have hx' : x ∈ (achart V x).val.source := mem_chart_source V x
  have hP : (metricMatrix (p + ddC n X (g-w)) (achart V x) (chartAt V x x)).PosDef :=
    he.symm ▸ hpos
  have h := strict_lower hp u f hf ht D hd (g-w) x hh
    (positive_near _ (achart V x) hx' hP)
  refine le_trans (le_of_eq ?_) h
  rw [relativeDet_chart hp _ _ hx',relativeDet_chart hp (p + ddC n X (g-w)) _ hx']
  exact congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦
    A.det.re / (metricMatrix p (achart V x) (chartAt V x x)).det.re) he.symm

/-- One subsequence and one continuous limit work for all contacts. The
lower test is required to have a positive definite perturbed form at the
point of contact. The upper bound on the density of such a test is local. -/
theorem path_test_limit [NeZero n] [ConnectedSpace X]
    (hp : IsKahler p) (F : FunR) (x₀ : X) (s k : ℕ → ℝ) (u : ℕ → FunR)
    (hs : ∀ i, s i ∈ Icc (0:ℝ) 1) (hk : ∀ i, 0 < k i)
    (hu : ∀ i, u i x₀ = 0) (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = k i * Real.exp (s i * F x))
    {r : ℝ} (hr : Tendsto s atTop (𝓝 r)) :
    ∃ (b δ : ℝ) (f : X → ℝ) (φ : ℕ → ℕ), 0 < b ∧ 0 < δ ∧ Tendsto k atTop (𝓝 b) ∧
      (∫ x, b * Real.exp (r * F x) ∂μ(hp)) = (∫ _ : X, (1:ℝ) ∂μ(hp)) ∧
      Continuous f ∧ StrictMono φ ∧ f x₀ = 0 ∧
      TendstoUniformly (fun i ↦ ⇑(u (φ i))) f atTop ∧
      (∀ (g : FunR) (x : X), IsLocalMax (fun y ↦ f y - g y) x →
        b * Real.exp (r * F x) ≤ relativeDet hp (p + ddC n X g) x ∧
        δ • metricMatrix p (achart V x) (chartAt V x x) ≤
          metricMatrix (p + ddC n X g) (achart V x) (chartAt V x x)) ∧
      ∀ (g : FunR) (x : X), IsLocalMin (fun y ↦ f y - g y) x →
        (metricMatrix (p + ddC n X g) (achart V x) (chartAt V x x)).PosDef →
        relativeDet hp (p + ddC n X g) x ≤ b * Real.exp (r * F x) := by
  obtain ⟨b,δ,f,φ,hb,hδ,ht,hM,hf,hφ,hx,hv,hh⟩ :=
    path_upper_limit hp F x₀ s k u hs hk hu hq he hr
  refine ⟨b,δ,f,φ,hb,hδ,ht,hM,hf,hφ,hx,hv,hh,?_⟩
  refine uniform_lower hp (fun i ↦ u (φ i)) f hf hv (fun x ↦ b * Real.exp (r * F x)) ?_
  intro x v h
  simp_rw [he]
  exact (ht.comp hφ.tendsto_atTop).mul
    ((hr.comp hφ.tendsto_atTop).mul ((F.contMDiff.continuous.tendsto x).comp h)).rexp

end KAWA.Yau
