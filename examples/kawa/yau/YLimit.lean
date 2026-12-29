module

public import YPath

/-! # Stability of the complex Monge–Ampère continuity path

Pass the matrix lower bound and the prescribed-density equation to a
given smooth limit. Compactness and smoothness of limits are separate
issues. A single base point also determines the limiting multiplier.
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

variable {ι : Type*} {l : Filter ι}
  {σ κ : ι → ℝ} {s k δ : ℝ}

omit [T2Space X] [CompactSpace X] in
private theorem limit_matrix (p : ↥(closedForms n X))
    {v : ι → FunR} {u : FunR}
    (hd : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Tendsto (fun i ↦ metricMatrix (ddC n X (v i)) e z) l (𝓝 (metricMatrix (ddC n X u) e z)))
    (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
    Tendsto (fun i ↦ metricMatrix (p + ddC n X (v i)) e z) l
      (𝓝 (metricMatrix (p + ddC n X u) e z)) := by
  simp_rw [metricMatrix_add]
  exact tendsto_const_nhds.add (hd e z hz)

private theorem limit_density (hp : IsKahler p)
    {v : ι → FunR} {u : FunR}
    (hd : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Tendsto (fun i ↦ metricMatrix (ddC n X (v i)) e z) l (𝓝 (metricMatrix (ddC n X u) e z)))
    (x : X) :
    Tendsto (fun i ↦ relativeDet hp (p + ddC n X (v i)) x) l
      (𝓝 (relativeDet hp (p + ddC n X u) x)) := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source V x
  have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.det.re) :=
    Complex.continuous_re.comp continuous_id.matrix_det
  simp_rw [relativeDet_chart hp _ e hx]
  exact ((hc.tendsto _).comp (limit_matrix p hd e _ (e.val.map_source hx))).div_const _

variable [l.NeBot]

/-- Uniform ellipticity and the exact determinant equation survive chartwise
convergence of complex Hessians. Strict positivity of the limiting
multiplier follows without assuming strict positivity along the net. -/
theorem path_limit [Nonempty X] (hp : IsKahler p) (F : FunR)
    (hs : Tendsto σ l (𝓝 s)) (hk : Tendsto κ l (𝓝 k))
    {v : ι → FunR} {u : FunR}
    (hd : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Tendsto (fun i ↦ metricMatrix (ddC n X (v i)) e z) l (𝓝 (metricMatrix (ddC n X u) e z)))
    (hδ : 0 < δ)
    (hl : ∀ᶠ i in l, ∀ (e : Chart n X) z, z ∈ e.val.target →
      δ • metricMatrix p e z ≤ metricMatrix (p + ddC n X (v i)) e z)
    (he : ∀ᶠ i in l, ∀ x,
      relativeDet hp (p + ddC n X (v i)) x = κ i * Real.exp (σ i * F x)) :
    (∀ (e : Chart n X) z, z ∈ e.val.target →
      δ • metricMatrix p e z ≤ metricMatrix (p + ddC n X u) e z) ∧
    IsKahler (p + ddC n X u) ∧ 0 < k ∧
    ∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x) := by
  have hlim (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
      δ • metricMatrix p e z ≤ metricMatrix (p + ddC n X u) e z :=
    ge_of_tendsto (limit_matrix p hd e z hz) (hl.mono fun _ hi ↦ hi e z hz)
  have hq : IsKahler (p + ddC n X u) := by
    intro e z hz
    apply (positive_iff_posDef (metricMatrix_isHermitian _ e hz) (metricMatrix_eval _ e hz)).mpr
    have hpos := metricMatrix_posDef (hp.smul hδ) e hz
    rw [metricMatrix_smul] at hpos
    have h := hpos.add_posSemidef (Matrix.le_iff.mp (hlim e z hz))
    rwa [add_sub_cancel] at h
  have hdet (x : X) : relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x) := by
    apply tendsto_nhds_unique (limit_density hp hd x)
    exact (hk.mul (hs.mul_const (F x)).rexp).congr' (he.mono fun _ hi ↦ (hi x).symm)
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx := Mass.det_pos hp hq x
  rw [hdet] at hx
  exact ⟨hlim,hq,pos_of_mul_pos_left hx (Real.exp_pos _).le,hdet⟩

/-- For a net normalized at one fixed point, convergence of the multiplier
is automatic from the equation there. No convergent subsequence of scalar
normalization constants needs to be chosen. -/
theorem normalized_path_limit (hp : IsKahler p) (F : FunR) (x₀ : X)
    {v : ι → FunR} {u : FunR} (hs : Tendsto σ l (𝓝 s))
    (hv : ∀ x : X, Tendsto (fun i ↦ v i x) l (𝓝 (u x)))
    (hbase : ∀ᶠ i in l, v i x₀ = 0)
    (hd : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Tendsto (fun i ↦ metricMatrix (ddC n X (v i)) e z) l (𝓝 (metricMatrix (ddC n X u) e z)))
    (hδ : 0 < δ)
    (hl : ∀ᶠ i in l, ∀ (e : Chart n X) z, z ∈ e.val.target →
      δ • metricMatrix p e z ≤ metricMatrix (p + ddC n X (v i)) e z)
    (he : ∀ᶠ i in l, ∀ x,
      relativeDet hp (p + ddC n X (v i)) x = κ i * Real.exp (σ i * F x)) :
    ∃ k : ℝ, Tendsto κ l (𝓝 k) ∧ u x₀ = 0 ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target →
        δ • metricMatrix p e z ≤ metricMatrix (p + ddC n X u) e z) ∧
      IsKahler (p + ddC n X u) ∧ 0 < k ∧
      ∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x) := by
  let : Nonempty X := ⟨x₀⟩
  let k := relativeDet hp (p + ddC n X u) x₀ / Real.exp (s * F x₀)
  have hk : Tendsto κ l (𝓝 k) := by
    apply ((limit_density hp hd x₀).div (hs.mul_const (F x₀)).rexp (Real.exp_pos _).ne').congr'
    filter_upwards [he] with i hi
    exact (div_eq_iff (Real.exp_pos _).ne').mpr (hi x₀)
  have hu : u x₀ = 0 := tendsto_nhds_unique ((hv x₀).congr' hbase) tendsto_const_nhds
  exact ⟨k,hk,hu,path_limit hp F hs hk hd hδ hl he⟩

/-- Closure from the prescribed volume alone. The logarithmic multiplier
estimate rules out volume collapse. A positive semidefinite matrix limit
with nonzero determinant is positive definite. This argument works in
all dimensions and requires no connectedness or uniform trace bound. -/
theorem direct_path_closure (hp : IsKahler p) (F : FunR) (x₀ : X)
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
      IsKahler (p + ddC n X u) ∧ 0 < k ∧
      ∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x) := by
  let : Nonempty X := ⟨x₀⟩
  let k := relativeDet hp (p + ddC n X u) x₀ / Real.exp (s * F x₀)
  have hlim : Tendsto κ l (𝓝 k) := by
    apply ((limit_density hp hd x₀).div (hs.mul_const (F x₀)).rexp (Real.exp_pos _).ne').congr'
    filter_upwards [he] with i hi
    exact (div_eq_iff (Real.exp_pos _).ne').mpr (hi x₀)
  have hu : u x₀ = 0 := tendsto_nhds_unique ((hv x₀).congr' hbase) tendsto_const_nhds
  obtain ⟨C,_,hC⟩ := bounded_smooth F
  have hpos : 0 < k := by
    apply lt_of_lt_of_le (Real.exp_pos (-C))
    apply ge_of_tendsto hlim
    filter_upwards [hI,hq,hk,he] with i hi hqi hki hei
    have hlog := (path_log_bound hp F hC (v i) hqi rfl hi hki hei).1
    exact (Real.le_log_iff_exp_le hki).mp (abs_le.mp hlog).1
  have hdet (x : X) : relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x) := by
    apply tendsto_nhds_unique (limit_density hp hd x)
    exact (hlim.mul (hs.mul_const (F x)).rexp).congr' (he.mono fun _ hi ↦ (hi x).symm)
  refine ⟨k,hlim,hu,?_,hpos,hdet⟩
  intro e z hz
  apply (positive_iff_posDef (metricMatrix_isHermitian _ e hz) (metricMatrix_eval _ e hz)).mpr
  have hps : 0 ≤ metricMatrix (p + ddC n X u) e z :=
    ge_of_tendsto (limit_matrix p hd e z hz)
      (hq.mono fun _ hi ↦ (metricMatrix_posDef hi e hz).posSemidef.nonneg)
  apply ((Matrix.nonneg_iff_posSemidef.mp hps).posDef_iff_det_ne_zero).mpr
  intro hzero
  have h := hdet (e.val.symm z)
  rw [relativeDet_chart hp _ e (e.val.map_target hz), e.val.right_inv hz, hzero,
    Complex.zero_re, zero_div] at h
  exact (mul_pos hpos (Real.exp_pos _)).ne' h.symm

end KAWA.Yau
