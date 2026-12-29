module

import ChartCoefficients
import Mathlib.Util.AssertNoSorry

/-!
# Calls through the public chart coefficient API

The last two calls specialize to a fixed Kähler form. The last one
checks the forced time derivative at zero in real and imaginary coordinates.
-/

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

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {S : ℝ} {w : ℝ → ↥(closedForms n X)} {b : ↥(closedForms n X)}

assert_no_sorry inverse_metric_cylinder_holder
assert_no_sorry exists_chart_heat_coefficients
assert_no_sorry exists_metric_chart_heat_radius
assert_no_sorry exists_autonomous_chart_heat_radius

example (e : Chart n X)
    (hw : SmoothMetricFamily w S) (hs : (r : ℝ)^2 < S)
    (hp : ∀ t ∈ Icc 0 ((r : ℝ)^2), IsKahler (w t))
    (hl : MapsTo L (Metric.closedBall x₀ (r : ℝ)) e.val.target) (hr : r ≤ 1) (ha : α ≤ 1) :
    ∃ D : ℝ≥0, HolderWith D α
      ((Q).domRestrict fun p ↦ (metricMatrix (w p.time) e (L p.space))⁻¹) :=
  inverse_metric_cylinder_holder L e hw hs hp hl hr ha

example (e : Chart n X) (hx : L x₀ ∈ e.val.target)
    (hw : SmoothMetricFamily w S) (hS : 0 < S) (hp : ∀ t ∈ Ico 0 S, IsKahler (w t))
    (ha : α ≤ 1) :
    ∃ r : ℝ≥0, 0 < r ∧ r ≤ 1 ∧ (r : ℝ)^2 < S ∧
      MapsTo L (Metric.closedBall x₀ (r : ℝ)) e.val.target ∧
      ∃ D B : ℝ≥0, HolderWith D α
        ((parabolicCylinder (Icc (0 : ℝ) ((r : ℝ)^2)) (Metric.closedBall x₀ (r : ℝ))).domRestrict
          fun p ↦ (metricMatrix (w p.time) e (L p.space))⁻¹) ∧
        ∀ i j, HolderWith B α
          ((parabolicCylinder (Icc (0 : ℝ) ((r : ℝ)^2)) (Metric.closedBall x₀ (r : ℝ))).domRestrict
            fun p ↦ complexHeatMatrix L (metricMatrix (w p.time) e (L p.space)) i j) :=
  exists_chart_heat_coefficients L e hx hw hS hp ha

example [DecidableEq ι] [Nonempty ι]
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
          (Metric.closedBall x₀ (s : ℝ))) (fun t ↦ u t ∘ L) ≤ ↑(M * C) :=
  exists_metric_chart_heat_radius L e hx hw hS hp ha ha'

example [DecidableEq ι] [Nonempty ι]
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
          (Metric.closedBall (L.symm z) (s : ℝ))) (fun t ↦ u t ∘ L) ≤ ↑(M * C) :=
  exists_autonomous_chart_heat_radius L e hz hb ha ha'

example (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hb : IsKahler b) (ha : α ≤ 1) :
    ∃ r : ℝ≥0, 0 < r ∧ MapsTo L (Metric.closedBall (L.symm z) (r : ℝ)) e.val.target ∧
      ∃ C : ℝ≥0, ∀ i j, HolderWith C α
        ((parabolicCylinder (Icc (0 : ℝ) ((r : ℝ)^2))
          (Metric.closedBall (L.symm z) (r : ℝ))).domRestrict
            fun p ↦ complexHeatMatrix L (metricMatrix b e (L p.space)) i j) := by
  have hw : SmoothMetricFamily (fun _ ↦ b) 1 := by
    intro j t y _ hy
    exact ⟨fun p ↦ metricMatrix b j p.2,
      (metricMatrix_smooth b j hy).comp (f := Prod.snd) (t, y) contDiffAt_snd, EventuallyEq.rfl⟩
  have hx : L (L.symm z) ∈ e.val.target := by rwa [L.apply_symm_apply]
  obtain ⟨r, hr, _, _, hL, _, C, _, hc⟩ := exists_chart_heat_coefficients L e hx hw
    zero_lt_one (fun _ _ ↦ hb) ha
  exact ⟨r, hr, hL, C, hc⟩

example [NeZero n] (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hb : IsKahler b) (ha : 0 < α) (ha' : α < 1) :
    let A := realCoordinates n
    ∃ s : ℝ≥0, 0 < s ∧ ∀ (C : ℝ≥0) (g : ℝ → V → ℝ),
      (∀ p ∈ parabolicCylinder (Icc (0 : ℝ) ((s : ℝ)^2))
        (Metric.closedBall (A.symm z) (s : ℝ)), ‖g p.time (A p.space)‖ ≤ C) →
      HolderWith C α ((parabolicCylinder (Icc (0 : ℝ) ((s : ℝ)^2))
        (Metric.closedBall (A.symm z) (s : ℝ))).domRestrict fun p ↦ g p.time (A p.space)) →
      ∃ u : ℝ → V → ℝ, u 0 = 0 ∧
        IsParabolicC2On (parabolicCylinder (Icc 0 ((s : ℝ)^2))
          (A '' Metric.closedBall (A.symm z) (s : ℝ))) u ∧
        ∀ y ∈ A '' Metric.closedBall (A.symm z) (s : ℝ),
          derivWithin (fun t ↦ u t y) (Icc 0 ((s : ℝ)^2)) 0 = g 0 y := by
  intro A
  obtain ⟨s, hs, _, _, _, h⟩ := exists_autonomous_chart_heat_radius A e hz hb ha ha'
  refine ⟨s, hs, ?_⟩
  intro C g hC hg
  obtain ⟨u, h0, hu, hp, _⟩ := h C g hC hg
  refine ⟨u, h0, hu, ?_⟩
  intro y hy
  have hs' : 0 < (s : ℝ)^2 := pow_pos (by exact_mod_cast hs) _
  have ht : (0 : ℝ) ∈ Icc (0 : ℝ) ((s : ℝ)^2) := ⟨le_rfl, hs'.le⟩
  rw [((hp 0 ht y hy).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hs' 0 ht)]
  have hzero : leviMatrix (0 : V →L[ℝ] V →L[ℝ] ℝ) = (0 : Mat) := by
    ext i j
    simp [leviMatrix, leviValue]
    rfl
  simp [h0, hzero]

end KAWA
