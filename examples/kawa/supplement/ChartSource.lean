module

public import LeanGeometry.KahlerRicciFlow.HeatConstruction
public import ChartCoefficients

/-!
# Restricting global chart forcing to Qin's local parabolic cylinders
-/

public section
namespace KAWA
open Set LeanGeometry
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal Matrix.Norms.Elementwise
set_option maxHeartbeats 1200000

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
variable (L : EuclideanSpace ℝ ι ≃L[ℝ] (Fin n → ℂ))
private theorem weight_le (α : ℝ≥0) (p q : ParabolicPoint EU) :
    (dist (L p.space) (L q.space) ^ 2 + |p.time - q.time|) ^ ((α : ℝ)/2) ≤
      (‖L.toContinuousLinearMap‖ ^ 2 + 1) ^ ((α : ℝ)/2) * dist p q ^ (α : ℝ) := by
  have hd : dist p q = max (|p.time - q.time| ^ (1/2 : ℝ)) (dist p.space q.space) :=
    dist_parabolicPoint _ _ _ _
  have ht : |p.time - q.time| ≤ dist p q ^ 2 := by
    nth_rw 1 [← Real.sq_sqrt (abs_nonneg (p.time-q.time))]
    rw [Real.sqrt_eq_rpow]
    exact pow_le_pow_left₀ (by positivity) (le_max_left _ _ |>.trans_eq hd.symm) 2
  have hs : dist (L p.space) (L q.space) ≤ ‖L.toContinuousLinearMap‖ * dist p q :=
    (L.toContinuousLinearMap.lipschitzWith.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      ((le_max_right _ _).trans_eq hd.symm) (norm_nonneg _))
  have he : (dist p q ^ 2) ^ ((α : ℝ)/2) = dist p q ^ (α : ℝ) := by
    rw [← Real.rpow_natCast (dist p q) 2, ← Real.rpow_mul dist_nonneg]
    norm_num
    congr 1
    ring
  rw [← he,← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  rw [add_mul,one_mul,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ dist_nonneg hs 2) ht

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] {s : Finset X}
    {K : X → Set (Fin n → ℂ)} {e : X → Chart n X} {α : ℝ≥0}
    {x₀ : EuclideanSpace ℝ ι} {r : ℝ≥0}
local notation "Q" => parabolicCylinder (Icc (0 : ℝ) ((r : ℝ)^2))
    (Metric.closedBall x₀ (r : ℝ))
/-- Common forcing bound on all subcylinders of a fixed chart.
The multiplicative loss depends only on the coordinate isomorphism
and exponent. -/
theorem restrict_chartForcing (i : ↥s) (hr : (r : ℝ)^2 ≤ 1)
    (hk : L '' Metric.closedBall x₀ (r : ℝ) ⊆ K i)
    (f : ↥(chartForcing s e K (α : ℝ))) :
    let g := fun p : ParabolicPoint EU ↦ f.val.1
      ((e i).val.symm (L p.space),projIcc 0 1 zero_le_one p.time)
    let C : ℝ≥0 := ‖f‖₊ * (1 + (‖L.toContinuousLinearMap‖₊ ^ 2 + 1) ^ ((α : ℝ)/2))
    (∀ p ∈ Q, ‖g p‖ ≤ C) ∧ HolderWith C α ((Q).domRestrict g) := by
  intro g C
  have hf := (holderGraph.norm_le_iff f (norm_nonneg _)).mp le_rfl
  have hc : (C : ℝ) = ‖f‖ * (1 + (‖L.toContinuousLinearMap‖ ^ 2 + 1) ^ ((α : ℝ)/2)) := by
    simp only [C,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one,NNReal.coe_pow,
      NNReal.coe_rpow,coe_nnNorm]
  constructor
  · intro p _
    apply (hf.1 _).trans
    rw [hc,mul_add,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  let a (p : ↥Q) : ↥(J ×ˢ K i) :=
    ⟨(p.val.time, L p.val.space),⟨p.property.1.1,p.property.1.2.trans hr⟩,
      hk ⟨_,p.property.2,rfl⟩⟩
  have ha (p : ↥Q) : projIcc 0 1 zero_le_one p.val.time =
      (⟨(a p).val.1,(a p).property.1⟩ : ↥J) :=
    projIcc_of_mem _ (a p).property.1
  intro p q
  by_cases h : p = q
  · subst q
    simp
  let D := dist (L p.val.space) (L q.val.space) ^ 2 + |p.val.time - q.val.time|
  have hd : 0 < D := by
    by_cases he : p.val.space = q.val.space
    · have hn : p.val.time ≠ q.val.time := by
        intro ht
        apply h
        apply Subtype.ext
        rw [← parabolicPoint_time_space p.val,← parabolicPoint_time_space q.val,ht,he]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (abs_pos.mpr (sub_ne_zero.mpr hn))
    exact add_pos_of_pos_of_nonneg (pow_pos (dist_pos.mpr (fun h ↦ he (L.injective h))) 2)
      (abs_nonneg _)
  have hv : ‖(g p - g q) / D ^ ((α : ℝ)/2)‖ ≤ ‖f‖ := by
    dsimp only [g]
    rw [ha,ha]
    exact hf.2 ⟨i,a p,a q⟩
  rw [norm_div,Real.norm_of_nonneg (Real.rpow_pos_of_pos hd _).le] at hv
  have he : dist (g p) (g q) ≤ C * dist p q ^ (α : ℝ) := by
    rw [hc,mul_assoc,dist_eq_norm]
    refine ((div_le_iff₀ (Real.rpow_pos_of_pos hd _)).mp hv).trans ?_
    refine mul_le_mul_of_nonneg_left ((weight_le L α p q).trans ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  rw [edist_dist,edist_dist]
  have ht := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg] at ht
  exact ht

open scoped Manifold Topology ContDiff
variable [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {S : ℝ} {w : ℝ → ↥(closedForms n X)}

/-- Local zero-initial heat equation for the actual trial metric and
every global source in the forcing graph. Choose the cylinder and estimate
once at each point of a covering chart, before choosing the source. -/
theorem exists_local_heat_of_chartForcing [DecidableEq ι] [Nonempty ι]
    (i : ↥s) (hx : L x₀ ∈ interior (K i)) (hk : K i ⊆ (e i).val.target)
    (hw : SmoothMetricFamily w S) (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (ha : 0 < α) (hl : α < 1) :
    ∃ r : ℝ≥0, 0 < r ∧ (r : ℝ)^2 ≤ 1 ∧
      L '' Metric.closedBall x₀ (r : ℝ) ⊆ K i ∧ ∃ M : ℝ≥0,
      ∀ f : ↥(chartForcing s e K (α : ℝ)), ∃ u : ℝ → V → ℝ, u 0 = 0 ∧
        IsParabolicC2On (parabolicCylinder (Icc 0 ((r : ℝ)^2))
          (L '' Metric.closedBall x₀ (r : ℝ))) u ∧
        (∀ t ∈ Icc 0 ((r : ℝ)^2), ∀ z ∈ L '' Metric.closedBall x₀ (r : ℝ),
          HasDerivAt (fun a ↦ u a z)
            (((metricMatrix (w t) (e i) z)⁻¹ *
              leviMatrix (fderiv ℝ (fderiv ℝ (u t)) z)).trace.re +
              f.val.1 ((e i).val.symm z,projIcc 0 1 zero_le_one t)) t) ∧
        eParabolicC2HolderGaugeOn α (parabolicCylinder (Icc 0 ((r : ℝ)^2))
          (Metric.closedBall x₀ (r : ℝ))) (fun t ↦ u t ∘ L) ≤ ↑(M * ‖f‖₊) := by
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
  obtain ⟨r,hr',hrR,M,hM⟩ := exists_local_complex_heat_radius L x₀
    (fun t z ↦ metricMatrix (w t) (e i) z)
    (metricMatrix_posDef (hp 0 ⟨le_rfl,zero_le_one⟩) (e i) (hk (interior_subset hx)))
    ha hl hr hB
  have h1 : (r : ℝ)^2 ≤ 1 := pow_le_one₀ r.coe_nonneg
    (le_trans (show (r : ℝ) ≤ R from hrR) hr1)
  have hK : L '' Metric.closedBall x₀ (r : ℝ) ⊆ K i :=
    (image_mono (Metric.closedBall_subset_closedBall (show (r : ℝ) ≤ R from hrR))).trans hsub
  let C : ℝ≥0 := 1 + (‖L.toContinuousLinearMap‖₊ ^ 2 + 1) ^ ((α : ℝ)/2)
  refine ⟨r,hr',h1,hK,M*C,fun f ↦ ?_⟩
  have hf := restrict_chartForcing (α := α) L i h1 hK f
  rw [mul_assoc M, mul_comm C]
  exact hM _ (fun t z ↦ f.val.1 ((e i).val.symm z,projIcc 0 1 zero_le_one t)) hf.1 hf.2

end KAWA
