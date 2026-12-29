module

public import ChartResponse
import Mathlib.Util.AssertNoSorry

/-!
# Client for identifying chart responses

The second call uses the frozen metric and the sign convention for
defects in the short-time partition criterion. It requires only the
support and image inclusions available from the local partition.
-/

public section
namespace KAWA.ChartResponseClient

open Set KAWA.Cutoff
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal Manifold ContDiff Topology

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1800000

variable {n : ℕ} {I : Type*} [Fintype I]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {S : Finset X} {E : X → Chart n X}
    {K U : X → Set (Fin n → ℂ)} {β : ℝ}
local notation "Y" => EuclideanSpace ℝ I
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "P" => ChartPoints S K
local notation "D" => (potentialDomain S E K U β)
local notation "G" => (chartForcing S E K β)

example {m : ℝ → ↥(closedForms n X)}
    (F : Y ≃L[ℝ] V) (j : Chart n X)
    (hc : ∀ z, ∃ i ∈ S, z ∈ (E i).val.source ∧ (E i).val z ∈ interior (K i))
    (hK : ∀ z, IsCompact (K z) ∧ K z ⊆ (E z).val.target)
    (ho : ∀ z, IsOpen (U z)) (hk : ∀ z, K z ⊆ U z)
    (hp : ∀ t ∈ J, IsKahler (m t))
    {x : Y} {R T : ℝ≥0} (ht : 0 < T) (ht' : T ≤ 1)
    (hm : MapsTo F (Metric.closedBall x (R : ℝ)) j.val.target)
    {φ : Y → ℝ} (hs : tsupport φ ⊆ Metric.closedBall x (R : ℝ))
    {u : ℝ → Y → ℝ} (hr : IsParabolicC2On (cylinder x R T) u)
    (w : ↥D)
    (hi : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ z ∈ j.val.source,
      potentialValue w (z,t) = φ (F.symm (j.val z)) * u t (F.symm (j.val z)))
    (hz : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ z ∉ j.val.source, potentialValue w (z,t) = 0)
    (p : P) (hpt : p.2.val.1 ≤ T) :
    chartHeat (fun q => metricMatrix (m q.2.val.1) (E q.1) q.2.val.2) w p =
      cutoffHeatValue F m j φ u (chartPoint E p).1 p.2.val.1 :=
  chartHeat_eq_cutoffHeatValue F j hc hK ho hk hp ht ht' hm hs hr w hi hz p hpt

/-- Convert the additive chart error to the residual subtracted in the
global equation, preserving the actual chart representative. -/
theorem frozen_chart_response
    (F : Y ≃L[ℝ] V) (j : ↥S)
    (hc : ∀ z, ∃ i ∈ S, z ∈ (E i).val.source ∧ (E i).val z ∈ interior (K i))
    (hK : ∀ z, IsCompact (K z) ∧ K z ⊆ (E z).val.target)
    (ho : ∀ z, IsOpen (U z)) (hk : ∀ z, K z ⊆ U z)
    {m : ↥(closedForms n X)} (hp : IsKahler m)
    {x : Y} {r R T : ℝ≥0} (ht : 0 < T) (ht' : T ≤ 1) (hlt : r < R)
    (hm : F '' Metric.closedBall x (R : ℝ) ⊆ K j)
    {φ : Y → ℝ} (hs : tsupport φ ⊆ Metric.ball x (r : ℝ))
    {u : ℝ → Y → ℝ} (hr : IsParabolicC2On (cylinder x R T) u)
    (w : ↥D)
    (hi : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ z ∈ (E j).val.source,
      potentialValue w (z,t) = φ (F.symm ((E j).val z)) * u t (F.symm ((E j).val z)))
    (hz : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ z ∉ (E j).val.source, potentialValue w (z,t) = 0)
    {f d : ↥G} {ρ : X → ℝ}
    (hd : ∀ z, ∀ t : ↥J, t.val ≤ T →
      cutoffHeatValue F (fun _ => m) (E j) φ u z t.val =
        ρ z * f.val.1 (z,t) + d.val.1 (z,t))
    (p : P) (hpt : p.2.val.1 ≤ T) :
    chartHeat (fun q => metricMatrix m (E q.1) q.2.val.2) w p =
      ρ (chartPoint E p).1 * f.val.1 (chartPoint E p) - (-d).val.1 (chartPoint E p) := by
  have hsub : tsupport φ ⊆ Metric.closedBall x (R : ℝ) :=
    hs.trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by exact_mod_cast hlt.le)))
  have he := chartHeat_eq_cutoffHeatValue (w := fun _ => m) F (E j) hc hK ho hk
    (fun _ _ => hp) ht ht' (mapsTo_iff_image_subset.mpr (hm.trans (hK j).2))
    hsub hr w hi hz p hpt
  refine he.trans ((hd (chartPoint E p).1 (chartPoint E p).2 hpt).trans ?_)
  change _ + d.val.1 (chartPoint E p) = _ - -(d.val.1 (chartPoint E p))
  rw [sub_neg_eq_add]

end KAWA.ChartResponseClient

assert_no_sorry KAWA.chartHeat_eq_cutoffHeatValue
#print axioms KAWA.chartHeat_eq_cutoffHeatValue
assert_no_sorry KAWA.ChartResponseClient.frozen_chart_response
#print axioms KAWA.ChartResponseClient.frozen_chart_response
