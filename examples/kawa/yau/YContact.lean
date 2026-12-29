module

public import YCompare
public import YFlat

/-! # Pass the Monge–Ampère equation to a smooth uniform limit -/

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

/-- Remove the strictness requirement without changing the Hessian or the
density of the test at the touching point. -/
theorem uniform_upper (hp : IsKahler p) (u : ℕ → FunR) (f : X → ℝ) (hf : Continuous f)
    (ht : TendstoUniformly (fun i ↦ ⇑(u i)) f atTop)
    (hq : ∀ i, IsKahler (p + ddC n X (u i))) (δ : ℝ)
    (hl : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      δ • metricMatrix p e z ≤ metricMatrix (p + ddC n X (u i)) e z)
    (D : X → ℝ)
    (hd : ∀ x (v : ℕ → X), Tendsto v atTop (𝓝 x) →
      Tendsto (fun i ↦ relativeDet hp (p + ddC n X (u i)) (v i)) atTop (𝓝 (D x)))
    (g : FunR) (x : X) (hx : IsLocalMax (fun y ↦ f y - g y) x) :
    D x ≤ relativeDet hp (p + ddC n X g) x ∧
    δ • metricMatrix p (achart V x) (chartAt V x x) ≤
      metricMatrix (p + ddC n X g) (achart V x) (chartAt V x x) := by
  obtain ⟨w,hw,hn,hm⟩ := flat_minimum (n := n) x
  have hh : ∀ᶠ y in 𝓝[≠] x, f y - (g+w) y < f x - (g+w) x := by
    have hloc : ∀ᶠ y in 𝓝 x, f y - g y ≤ f x - g x := hx
    filter_upwards [hn, hloc.filter_mono nhdsWithin_le_nhds] with y hy h
    change f y - (g y + w y) < f x - (g x + w x)
    linarith only [hw,hy,h]
  obtain ⟨ha,hb⟩ := strict_upper hp u f hf ht hq δ hl D hd (g+w) x hh
  have he : metricMatrix (p + ddC n X (g+w)) (achart V x) (chartAt V x x) =
      metricMatrix (p + ddC n X g) (achart V x) (chartAt V x x) := by
    rw [map_add, metricMatrix_add, metricMatrix_add (ddC n X g),hm, add_zero,
      metricMatrix_add p]
  rw [he] at hb
  refine ⟨ha.trans_eq ?_,hb⟩
  have hx' : x ∈ (achart V x).val.source := mem_chart_source V x
  rw [relativeDet_chart hp _ _ hx', relativeDet_chart hp (p + ddC n X g) _ hx']
  exact congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦
    A.det.re / (metricMatrix p (achart V x) (chartAt V x x)).det.re) he

/-- Transport positivity from the preferred frame to every atlas frame. -/
theorem kahler_of_chart_bound (hp : IsKahler p) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x, δ • metricMatrix p (achart V x) (chartAt V x x) ≤
      metricMatrix q (achart V x) (chartAt V x x)) : IsKahler q := by
  intro d z hz
  let x := d.val.symm z
  let e := achart V x
  have hx : d.val.symm z ∈ e.val.source := mem_chart_source V x
  have he : metricMatrix (δ • p) e (e.val x) ≤ metricMatrix q e (e.val x) := by
    rw [metricMatrix_smul]
    exact h x
  have hl : metricMatrix (δ • p) d z ≤ metricMatrix q d z := by
    rw [metricMatrix_change _ d e hz hx,metricMatrix_change q d e hz hx]
    apply Matrix.le_iff.mpr
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (Matrix.le_iff.mp he).conjTranspose_mul_mul_same _
  apply (positive_iff_posDef (metricMatrix_isHermitian _ d hz) (metricMatrix_eval _ d hz)).mpr
  have hh := (metricMatrix_posDef (hp.smul hδ) d hz).add_posSemidef (Matrix.le_iff.mp hl)
  rwa [add_sub_cancel] at hh

/-- Smoothness of the limit suffices. Uniform ellipticity, convergence in the
uniform norm and the total mass identity replace second derivative convergence. -/
theorem smooth_uniform_solution (hp : IsKahler p) (u : ℕ → FunR) (g : FunR)
    (ht : TendstoUniformly (fun i ↦ ⇑(u i)) g atTop)
    (hq : ∀ i, IsKahler (p + ddC n X (u i))) (δ : ℝ) (hδ : 0 < δ)
    (hl : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      δ • metricMatrix p e z ≤ metricMatrix (p + ddC n X (u i)) e z)
    (D : X → ℝ) (hc : Continuous D)
    (hm : (∫ x, D x ∂μ(hp)) = ∫ _ : X, (1:ℝ) ∂μ(hp))
    (hd : ∀ x (v : ℕ → X), Tendsto v atTop (𝓝 x) →
      Tendsto (fun i ↦ relativeDet hp (p + ddC n X (u i)) (v i)) atTop (𝓝 (D x))) :
    IsKahler (p + ddC n X g) ∧ ∀ x, relativeDet hp (p + ddC n X g) x = D x := by
  have hx (x : X) : IsLocalMax (fun y ↦ g y - g y) x :=
    Eventually.of_forall fun _ ↦ by simp
  have h x := uniform_upper hp u g g.contMDiff.continuous ht hq δ hl D hd g x (hx x)
  exact ⟨kahler_of_chart_bound hp hδ (fun x ↦ (h x).2),
    density_of_lower hp g D hc hm (fun x ↦ (h x).1)⟩

end KAWA.Yau
