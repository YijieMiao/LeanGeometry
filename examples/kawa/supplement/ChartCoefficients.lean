module

public import ComplexSymbol
import all LeanGeometry.KahlerRicciFlow.ScalarEvolution
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith

/-!
# Hölder coefficients and local solutions in a Kähler chart

For the principal part in Tosatti, KAWA §3.3, (3.9), an arbitrary real
linear coordinate equivalence is allowed. Smoothness of the metric near
the initial slice is used only within the given half-open time interval.
-/

public section
namespace KAWA
open Matrix Set Filter
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped Manifold Topology ComplexOrder Matrix.Norms.Elementwise NNReal ENNReal ContDiff

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
variable (L : EuclideanSpace ℝ ι ≃L[ℝ] (Fin n → ℂ))
  {x₀ : EuclideanSpace ℝ ι} {α r : ℝ≥0}
local notation "Q" => parabolicCylinder (Icc (0 : ℝ) ((r : ℝ)^2)) (Metric.closedBall x₀ (r : ℝ))

private theorem cylinder_dist (hr : r ≤ 1) (p q : ↥Q) :
    dist (p.val.time, p.val.space) (q.val.time, q.val.space) ≤ dist p q ∧ dist p q ≤ 2 := by
  have hr' : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  have hr2 : (r : ℝ)^2 ≤ 1 := pow_le_one₀ r.coe_nonneg hr'
  have ht : |p.val.time - q.val.time| ≤ 1 := by
    have hp : p.val.time ∈ Icc (0 : ℝ) ((r : ℝ)^2) := p.property.1
    have hq : q.val.time ∈ Icc (0 : ℝ) ((r : ℝ)^2) := q.property.1
    rw [abs_sub_le_iff]
    constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
  have hx : dist p.val.space q.val.space ≤ 2 := by
    have hp := Metric.mem_closedBall.mp p.property.2
    have hq := Metric.mem_closedBall.mp q.property.2
    linarith [dist_triangle_right p.val.space q.val.space x₀]
  have he : dist p q = max (|p.val.time - q.val.time| ^ (1 / 2 : ℝ))
      (dist p.val.space q.val.space) := by
    rw [Subtype.dist_eq]
    simpa only [parabolicPoint_time_space] using
      dist_parabolicPoint p.val.time q.val.time p.val.space q.val.space
  rw [he, Prod.dist_eq, Real.dist_eq]
  constructor
  · apply max_le_max _ le_rfl
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) ht (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1))
  · exact max_le ((Real.rpow_le_one (abs_nonneg _) ht (by norm_num)).trans (by norm_num)) hx

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {S : ℝ} {w : ℝ → ↥(closedForms n X)} {b : ↥(closedForms n X)}

private theorem inverse_chart_lipschitz (e : Chart n X) (hw : SmoothMetricFamily w S)
    (hs : (r : ℝ)^2 < S) (hp : ∀ t ∈ Icc 0 ((r : ℝ)^2), IsKahler (w t))
    (hl : MapsTo L (Metric.closedBall x₀ (r : ℝ)) e.val.target) :
    ∃ D, LipschitzOnWith D (fun p : ℝ × V ↦ (metricMatrix (w p.1) e p.2)⁻¹)
      (Icc 0 ((r : ℝ)^2) ×ˢ (L '' Metric.closedBall x₀ (r : ℝ))) := by
  have hsub : Icc 0 ((r : ℝ)^2) ⊆ Ico 0 S := fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hs⟩
  have htarget : L '' Metric.closedBall x₀ (r : ℝ) ⊆ e.val.target := hl.image_subset
  have hk := (isCompact_closedBall x₀ (r : ℝ)).image L.continuous
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_Icc.prod hk)
  intro p h
  obtain ⟨A, hA, he⟩ := hw e p.1 p.2 (hsub h.1) (htarget h.2)
  have hi : IsUnit (A p).det := by
    rw [← he.eq_of_nhdsWithin ⟨hsub h.1, htarget h.2⟩]
    exact isUnit_iff_ne_zero.mpr (metricMatrix_posDef (hp p.1 h.1) e (htarget h.2)).det_pos.ne'
  have hd := (inverse_smooth hi).comp p hA
  obtain ⟨D, s, hn, hD⟩ := (hd.of_le (m := 1) (by simp)).exists_lipschitzOnWith
  refine ⟨D, s ∩ {q | metricMatrix (w q.1) e q.2 = A q},
    inter_mem (mem_nhdsWithin_of_mem_nhds hn)
      (he.filter_mono (nhdsWithin_mono _ (prod_mono hsub htarget))), ?_⟩
  intro x hx y hy
  dsimp only
  rw [show metricMatrix (w x.1) e x.2 = A x from hx.2, show metricMatrix (w y.1) e y.2 = A y from hy.2]
  exact hD hx.1 hy.1

/-- A smooth metric has a parabolically Hölder inverse on any chart cylinder
of radius at most one inside its spacetime domain. -/
theorem inverse_metric_cylinder_holder (e : Chart n X)
    (hw : SmoothMetricFamily w S) (hs : (r : ℝ)^2 < S)
    (hp : ∀ t ∈ Icc 0 ((r : ℝ)^2), IsKahler (w t))
    (hl : MapsTo L (Metric.closedBall x₀ (r : ℝ)) e.val.target) (hr : r ≤ 1) (ha : α ≤ 1) :
    ∃ D : ℝ≥0, HolderWith D α
      ((Q).domRestrict fun p ↦ (metricMatrix (w p.time) e (L p.space))⁻¹) := by
  obtain ⟨D, hD⟩ := inverse_chart_lipschitz L e hw hs hp hl
  let A := (ContinuousLinearMap.id ℝ ℝ).prodMap L.toContinuousLinearMap
  let K := ‖A‖₊
  have hL : LipschitzWith K (fun p : ℝ × EU ↦ (p.1, L p.2)) := A.lipschitzWith
  have hmem (p : ↥Q) : (p.val.time, L p.val.space) ∈
      Icc 0 ((r : ℝ)^2) ×ˢ (L '' Metric.closedBall x₀ (r : ℝ)) :=
    ⟨p.property.1, mem_image_of_mem _ p.property.2⟩
  have h : LipschitzWith (D * K)
      ((Q).domRestrict fun p ↦ (metricMatrix (w p.time) e (L p.space))⁻¹) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [NNReal.coe_mul, mul_assoc]
    refine (hD.dist_le_mul _ (hmem p) _ (hmem q)).trans
      (mul_le_mul_of_nonneg_left ?_ D.coe_nonneg)
    exact (hL.dist_le_mul (p.val.time, p.val.space) (q.val.time, q.val.space)).trans
      (mul_le_mul_of_nonneg_left (cylinder_dist hr p q).1 K.coe_nonneg)
  have hb (p q : ↥Q) : edist p q ≤ ((2 : ℝ≥0) : ℝ≥0∞) := by
    rw [edist_nndist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    simpa only [coe_nndist, NNReal.coe_ofNat] using (cylinder_dist hr p q).2
  exact ⟨_, HolderWith.of_le hb h.holderWith ha⟩

/-- Around any point of a holomorphic chart there is a closed initial
cylinder on which every real principal coefficient is Hölder with a
common constant. The inverse metric estimate on that same cylinder is
retained for use with the complex equation. -/
theorem exists_chart_heat_coefficients (e : Chart n X) (hx : L x₀ ∈ e.val.target)
    (hw : SmoothMetricFamily w S) (hS : 0 < S) (hp : ∀ t ∈ Ico 0 S, IsKahler (w t))
    (ha : α ≤ 1) :
    ∃ r : ℝ≥0, 0 < r ∧ r ≤ 1 ∧ (r : ℝ)^2 < S ∧
      MapsTo L (Metric.closedBall x₀ (r : ℝ)) e.val.target ∧
      ∃ D B : ℝ≥0, HolderWith D α
        ((parabolicCylinder (Icc (0 : ℝ) ((r : ℝ)^2)) (Metric.closedBall x₀ (r : ℝ))).domRestrict
          fun p ↦ (metricMatrix (w p.time) e (L p.space))⁻¹) ∧
        ∀ i j, HolderWith B α
          ((parabolicCylinder (Icc (0 : ℝ) ((r : ℝ)^2)) (Metric.closedBall x₀ (r : ℝ))).domRestrict
            fun p ↦ complexHeatMatrix L (metricMatrix (w p.time) e (L p.space)) i j) := by
  have hn : L ⁻¹' e.val.target ∈ 𝓝 x₀ :=
    L.continuous.continuousAt.preimage_mem_nhds (e.val.open_target.mem_nhds hx)
  obtain ⟨d, hd, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  let r : ℝ≥0 := ⟨min d (min 1 (S / 2)), by positivity⟩
  have hr : 0 < r := by
    change (0 : ℝ) < min d (min 1 (S / 2))
    positivity
  have hr₁ : (r : ℝ) ≤ 1 := min_le_of_right_le (min_le_left _ _)
  have hr₂ : (r : ℝ) ≤ S / 2 := min_le_of_right_le (min_le_right _ _)
  have hs : (r : ℝ)^2 < S := calc
    _ ≤ (r : ℝ) := by
      rw [pow_two]
      exact mul_le_of_le_one_right r.coe_nonneg hr₁
    _ < S := lt_of_le_of_lt hr₂ (half_lt_self hS)
  have hl : MapsTo L (Metric.closedBall x₀ (r : ℝ)) e.val.target :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hball
  obtain ⟨D, hD⟩ := inverse_metric_cylinder_holder L e hw hs
    (fun t ht ↦ hp t ⟨ht.1, ht.2.trans_lt hs⟩) hl hr₁ ha
  let P := parabolicCylinder (Icc (0 : ℝ) ((r : ℝ)^2)) (Metric.closedBall x₀ (r : ℝ))
  obtain ⟨B, hB⟩ := complexHeatMatrix_holder L
    (A := fun p : P ↦ metricMatrix (w p.val.time) e (L p.val.space)) hD
  exact ⟨r, hr, hr₁, hs, hl, D, B, hD, hB⟩

/-- The actual metric on a chart admits a local zero-initial equation
solver. The cylinder and the bound are independent of the forcing. The
solution is spatially local and satisfies no lateral boundary condition. -/
theorem exists_metric_chart_heat_radius [DecidableEq ι] [Nonempty ι]
    (e : Chart n X) (hx : L x₀ ∈ e.val.target)
    (hw : SmoothMetricFamily w S) (hS : 0 < S) (hp : ∀ t ∈ Ico 0 S, IsKahler (w t))
    (ha : 0 < α) (ha' : α < 1) :
    ∃ s : ℝ≥0, 0 < s ∧ s ≤ 1 ∧ (s : ℝ)^2 < S ∧
      MapsTo L (Metric.closedBall x₀ (s : ℝ)) e.val.target ∧ ∃ M : ℝ≥0,
    ∀ (C : ℝ≥0) (g : ℝ → V → ℝ),
      (∀ p ∈ parabolicCylinder (Icc (0 : ℝ) ((s : ℝ)^2)) (Metric.closedBall x₀ (s : ℝ)),
        ‖g p.time (L p.space)‖ ≤ C) →
      HolderWith C α ((parabolicCylinder (Icc (0 : ℝ) ((s : ℝ)^2))
        (Metric.closedBall x₀ (s : ℝ))).domRestrict fun p ↦ g p.time (L p.space)) →
      ∃ u : ℝ → V → ℝ, u 0 = 0 ∧
        IsParabolicC2On (parabolicCylinder (Icc 0 ((s : ℝ)^2))
          (L '' Metric.closedBall x₀ (s : ℝ))) u ∧
        (∀ t ∈ Icc 0 ((s : ℝ)^2), ∀ z ∈ L '' Metric.closedBall x₀ (s : ℝ),
          HasDerivAt (fun q ↦ u q z)
            (((metricMatrix (w t) e z)⁻¹ *
              leviMatrix (fderiv ℝ (fderiv ℝ (u t)) z)).trace.re + g t z) t) ∧
        eParabolicC2HolderGaugeOn α (parabolicCylinder (Icc 0 ((s : ℝ)^2))
          (Metric.closedBall x₀ (s : ℝ))) (fun t ↦ u t ∘ L) ≤ ↑(M * C) := by
  obtain ⟨r, hr, hr₁, hs, hl, D, _, hD, _⟩ :=
    exists_chart_heat_coefficients L e hx hw hS hp ha'.le
  have hA := metricMatrix_posDef (hp 0 ⟨le_rfl, hS⟩) e hx
  obtain ⟨s, hpos, hsr, M, hM⟩ := exists_local_complex_heat_radius L x₀
    (fun t ↦ metricMatrix (w t) e) hA ha ha' hr hD
  have hsr' : (s : ℝ) ≤ r := hsr
  exact ⟨s, hpos, hsr.trans hr₁,
    (pow_le_pow_left₀ s.coe_nonneg hsr' 2).trans_lt hs,
    hl.mono (Metric.closedBall_subset_closedBall hsr') (Subset.refl _), M, hM⟩

/-- In particular each fixed Kähler metric supplies a local autonomous
solver centered at any given point of the chart target. -/
theorem exists_autonomous_chart_heat_radius [DecidableEq ι] [Nonempty ι]
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hb : IsKahler b) (ha : 0 < α) (ha' : α < 1) :
    ∃ s : ℝ≥0, 0 < s ∧ s ≤ 1 ∧
      MapsTo L (Metric.closedBall (L.symm z) (s : ℝ)) e.val.target ∧ ∃ M : ℝ≥0,
    ∀ (C : ℝ≥0) (g : ℝ → V → ℝ),
      (∀ p ∈ parabolicCylinder (Icc (0 : ℝ) ((s : ℝ)^2)) (Metric.closedBall (L.symm z) (s : ℝ)),
        ‖g p.time (L p.space)‖ ≤ C) →
      HolderWith C α ((parabolicCylinder (Icc (0 : ℝ) ((s : ℝ)^2))
        (Metric.closedBall (L.symm z) (s : ℝ))).domRestrict fun p ↦ g p.time (L p.space)) →
      ∃ u : ℝ → V → ℝ, u 0 = 0 ∧
        IsParabolicC2On (parabolicCylinder (Icc 0 ((s : ℝ)^2))
          (L '' Metric.closedBall (L.symm z) (s : ℝ))) u ∧
        (∀ t ∈ Icc 0 ((s : ℝ)^2), ∀ y ∈ L '' Metric.closedBall (L.symm z) (s : ℝ),
          HasDerivAt (fun q ↦ u q y)
            (((metricMatrix b e y)⁻¹ *
              leviMatrix (fderiv ℝ (fderiv ℝ (u t)) y)).trace.re + g t y) t) ∧
        eParabolicC2HolderGaugeOn α (parabolicCylinder (Icc 0 ((s : ℝ)^2))
          (Metric.closedBall (L.symm z) (s : ℝ))) (fun t ↦ u t ∘ L) ≤ ↑(M * C) := by
  have hw : SmoothMetricFamily (fun _ ↦ b) 1 := by
    intro j t y _ hy
    exact ⟨fun p ↦ metricMatrix b j p.2,
      (metricMatrix_smooth b j hy).comp (f := Prod.snd) (t, y) contDiffAt_snd, EventuallyEq.rfl⟩
  have hx : L (L.symm z) ∈ e.val.target := by rwa [L.apply_symm_apply]
  obtain ⟨s, hs, hs₁, _, hL, h⟩ := exists_metric_chart_heat_radius L e hx hw
    zero_lt_one (fun _ _ ↦ hb) ha ha'
  exact ⟨s, hs, hs₁, hL, h⟩

end KAWA
