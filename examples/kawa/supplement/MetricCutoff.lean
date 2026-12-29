module

public import ChartSource
public import CutoffError

/-!
# Cutoff errors for a covering chart with the actual metric and forcing

Choose the ball before the cutoff, the cutoff before the time bound,
and all these data before the right-hand side. The parameter ε controls
the local error relative to the original global source norm.
-/

public section
namespace KAWA
open Set Filter LeanGeometry Cutoff
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal Matrix.Norms.Elementwise Topology Manifold ContDiff
set_option maxHeartbeats 1500000

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {S : ℝ} {w : ℝ → ↥(closedForms n X)} {s : Finset X}
  {K : X → Set (Fin n → ℂ)} {e : X → Chart n X} {α : ℝ≥0}
  {x₀ : EuclideanSpace ℝ ι}
local notation "EU" => EuclideanSpace ℝ ι
local notation "J" => (Icc (0 : ℝ) 1)

/-- Local solution with small relative error for the cutoff equation.
The coordinates are real and the matrix is that of the complex trace operator. -/
theorem exists_chart_cutoff_control (L : EuclideanSpace ℝ ι ≃L[ℝ] (Fin n → ℂ))
    (i : ↥s) (hx : L x₀ ∈ interior (K i)) (hk : K i ⊆ (e i).val.target)
    (hw : SmoothMetricFamily w S) (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (ha : 0 < α) (hl : α < 1) :
    let A := fun t x ↦ complexHeatMatrix L (metricMatrix (w t) (e i) (L x))
    ∃ b : ℝ≥0, 0 < b ∧ b ≤ 1 ∧ L '' Metric.closedBall x₀ (b : ℝ) ⊆ K i ∧
      ∃ H : ℝ≥0, ∀ r < b, ∀ χ : EU → ℝ, ContDiff ℝ 3 χ →
        ∀ ε : ℝ≥0, 0 < ε → ∃ τ : ℝ≥0, 0 < τ ∧ τ ≤ b^2 ∧
        ∀ t ≤ τ, ∀ f : ↥(chartForcing s e K (α : ℝ)),
        let g := fun y : ParabolicPoint EU ↦ f.val.1
          ((e i).val.symm (L y.space),projIcc 0 1 zero_le_one y.time)
        ∃ u : ℝ → EU → ℝ, u 0 = 0 ∧ IsParabolicC2On (cylinder x₀ b t) u ∧
        (∀ p ∈ cylinder x₀ b t, HasDerivAt (fun z ↦ u z p.space)
          (matrixLap (A p.time p.space) (fderiv ℝ (fderiv ℝ (u p.time)) p.space)
            + g p) p.time) ∧
        eParabolicC2HolderGaugeOn α (cylinder x₀ b t) u ≤ ↑(H * ‖f‖₊) ∧
        Controlled α (ε * ‖f‖₊) (cylinder x₀ r t) (lower u) ∧
        Controlled α (ε * ‖f‖₊) (cylinder x₀ r t) (fun p ↦
          χ p.space * g p - (deriv (fun z ↦ χ p.space * u z p.space) p.time -
          matrixLap (A p.time p.space) (fderiv ℝ (fderiv ℝ (χ * u p.time)) p.space))) := by
  intro A
  have hn : L ⁻¹' K i ∈ 𝓝 x₀ :=
    L.continuous.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨d,hd,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  let R : ℝ≥0 := ⟨min d 1, by positivity⟩
  have hr : 0 < R := show (0 : ℝ) < min d 1 from by positivity
  have hr1 : (R : ℝ) ≤ 1 := min_le_right _ _
  have hr2 : (R : ℝ)^2 ≤ 1 := pow_le_one₀ R.coe_nonneg hr1
  have hsub : L '' Metric.closedBall x₀ (R : ℝ) ⊆ K i :=
    image_subset_iff.mpr ((Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hball)
  have hL : MapsTo L (Metric.closedBall x₀ (R : ℝ)) (e i).val.target :=
    mapsTo_iff_image_subset.mpr (hsub.trans hk)
  obtain ⟨B,hB⟩ := inverse_metric_cylinder_holder L (e i) hw (hr2.trans_lt hS)
    (fun t ht ↦ hp t ⟨ht.1,ht.2.trans hr2⟩) hL (show R ≤ 1 from hr1) hl.le
  let P := parabolicCylinder (Icc (0 : ℝ) ((R : ℝ)^2)) (Metric.closedBall x₀ (R : ℝ))
  obtain ⟨D,hD⟩ := complexHeatMatrix_holder L
    (A := fun p : P ↦ metricMatrix (w p.val.time) (e i) (L p.val.space)) hB
  have had : ∀ i j, HolderWith D α
      ((cylinder x₀ R (R^2)).domRestrict fun p ↦ A p.time p.space i j) := by
    rw [cylinder, NNReal.coe_pow]
    exact hD
  obtain ⟨b,hb,hbR,M,hM⟩ := exists_local_solution_with_small_error x₀ A
    (complexHeatMatrix_posDef L
      (metricMatrix_posDef (hp 0 ⟨le_rfl,zero_le_one⟩) (e i) (hk (interior_subset hx))))
    ha hl hr had
  let C : ℝ≥0 := 1 + (‖L.toContinuousLinearMap‖₊ ^ 2 + 1) ^ ((α : ℝ)/2)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨b,hb,hbR.trans (show R ≤ 1 from hr1),
    (image_mono (Metric.closedBall_subset_closedBall (show (b : ℝ) ≤ R from hbR))).trans hsub,
    M * C,?_⟩
  intro r hrb χ hχ ε hε
  obtain ⟨τ,hτ,ht,hs⟩ := hM r hrb χ hχ (ε / C) (by positivity)
  refine ⟨τ,hτ,ht,?_⟩
  intro t hlt f g
  have hf : Controlled α (C * ‖f‖₊) (cylinder x₀ R (R^2)) g := by
    unfold cylinder
    rw [NNReal.coe_pow,mul_comm]
    exact restrict_chartForcing (α := α) L i hr2 hsub f
  have hl' := hf.mono (cylinder_mono hbR
    ((hlt.trans ht).trans (pow_le_pow_left₀ (by positivity) hbR 2))) le_rfl
  have hu := hs t hlt (C * ‖f‖₊) (fun t x ↦ g (parabolicPoint t x)) hl'
  rw [← mul_assoc M, ← mul_assoc (ε / C), div_mul_cancel₀ ε hC.ne'] at hu
  exact hu

end KAWA
