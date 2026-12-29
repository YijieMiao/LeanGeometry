module

public import YLimit
public import YMatrix
public import YCZero

/-!
# The normalized path at a given smooth limit

The inverse trace bound is uniform in the parameter, the scalar
multiplier and the solution. It yields a common matrix lower bound
before the passage to the limit. Only convergence of functions and
complex Hessians to those of a given smooth potential is used here.
-/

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

variable [NeZero n] [ConnectedSpace X]
  {ι : Type*} {l : Filter ι} [l.NeBot] {σ κ : ι → ℝ} {s : ℝ}

/-- One constant gives both matrix estimates for every solution
along the entire path, prior to selecting a convergent net. -/
theorem path_matrix_equivalence (hp : IsKahler p) (F : FunR) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 0 < k → ∀ (u : FunR) (q : ↥(closedForms n X)),
      IsKahler q → q = p + ddC n X u →
      (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        C⁻¹ • metricMatrix p e z ≤ metricMatrix q e z ∧
          metricMatrix q e z ≤ C • metricMatrix p e z := by
  obtain ⟨C,hC,H⟩ := path_equivalence hp F
  refine ⟨C,hC,?_⟩
  intro s hs k hk u q hq hu he e z hz
  have ht := (H s hs k hk u q hq hu he).1
  exact ⟨inverse_trace_to_matrix hp hq hC (fun x ↦ (ht x).2) e z hz,
    trace_to_matrix hp hq (fun x ↦ (ht x).1) e z hz⟩

/-- The smooth limit of a net of normalized path solutions solves
the limiting equation. The positive multiplier and its convergence
are consequences of the equation at the base point. -/
theorem normalized_path_closure (hp : IsKahler p) (F : FunR) (x₀ : X)
    {v : ι → FunR} {u : FunR} (hs : Tendsto σ l (𝓝 s))
    (hv : ∀ x : X, Tendsto (fun i ↦ v i x) l (𝓝 (u x)))
    (hbase : ∀ᶠ i in l, v i x₀ = 0)
    (hd : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Tendsto (fun i ↦ metricMatrix (ddC n X (v i)) e z) l (𝓝 (metricMatrix (ddC n X u) e z)))
    (hI : ∀ᶠ i in l, σ i ∈ Icc (0:ℝ) 1)
    (hq : ∀ᶠ i in l, IsKahler (p + ddC n X (v i)))
    (hk : ∀ᶠ i in l, 0 < κ i)
    (he : ∀ᶠ i in l, ∀ x,
      relativeDet hp (p + ddC n X (v i)) x = κ i * Real.exp (σ i * F x)) :
    ∃ k : ℝ, Tendsto κ l (𝓝 k) ∧ u x₀ = 0 ∧
      (∃ C : ℝ, 0 < C ∧ ∀ (e : Chart n X) z, z ∈ e.val.target →
        C⁻¹ • metricMatrix p e z ≤ metricMatrix (p + ddC n X u) e z ∧
          metricMatrix (p + ddC n X u) e z ≤ C • metricMatrix p e z) ∧
      IsKahler (p + ddC n X u) ∧ 0 < k ∧
      ∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x) := by
  obtain ⟨C,hC,H⟩ := path_matrix_equivalence hp F
  have hl : ∀ᶠ i in l, ∀ (e : Chart n X) z, z ∈ e.val.target →
      C⁻¹ • metricMatrix p e z ≤ metricMatrix (p + ddC n X (v i)) e z := by
    filter_upwards [hI,hq,hk,he] with i hi hqi hki hei
    exact fun e z hz ↦ (H _ hi _ hki (v i) _ hqi rfl hei e z hz).1
  obtain ⟨k,hk',hu,_,hq',hk0,he'⟩ :=
    normalized_path_limit hp F x₀ hs hv hbase hd (inv_pos.mpr hC) hl he
  have hI' := isClosed_Icc.mem_of_tendsto hs hI
  exact ⟨k,hk',hu,⟨C,hC,H s hI' k hk0 u _ hq' rfl he'⟩,hq',hk0,he'⟩

end KAWA.Yau
