module

public import EuclideanTransfer
public import BiholoPullback

/-! # Invariance of Kähler volume under holomorphic coordinate transport -/

public section
noncomputable section
namespace KAWA
open Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open scoped Topology ContDiff Manifold
attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (Fin n → ℂ) M] [ChartedSpace (Fin n → ℂ) N]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
set_option maxHeartbeats 1300000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

local notation "C" => 𝓘(ℂ,V)
variable [IsManifold 𝓘(ℂ,Fin n → ℂ) ω M] [IsManifold 𝓘(ℂ,Fin n → ℂ) ω N]
  {p : ↥(closedForms n M)} {q : ↥(closedForms n N)}


variable [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]

theorem realMetric_transfer (g : Diffeomorph C C M N ω) (hp : IsKahler p) (hq : IsKahler q)
    (h : ∀ (e : Chart n M) (f : Chart n N) (z : V), z ∈ e.val.target →
      g (e.val.symm z) ∈ f.val.source → ∀ u v : V,
      p.val e z ![u,v] = q.val f (f.val (g (e.val.symm z)))
        ![fderiv ℂ (f.val ∘ g ∘ e.val.symm) z u, fderiv ℂ (f.val ∘ g ∘ e.val.symm) z v]) :
    realMetric hp = pullbackMetricCross (realMetric hq) (realDiffeomorph g) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x u v
  have hx : x ∈ (chartAt V x).source := mem_chart_source _ _
  have hf : g ((chartAt V x).symm (chartAt V x x)) ∈ (chartAt V (g x)).source := by
    rw [(chartAt V x).left_inv hx]
    exact mem_chart_source _ _
  have hh := h (achart V x) (achart V (g x)) (chartAt V x x) ((chartAt V x).map_source hx)
    hf ((euclideanModelEquiv n).symm u) (Complex.I • (euclideanModelEquiv n).symm v)
  simp only [achart,(chartAt V x).left_inv hx,map_smul] at hh
  rw [pullbackMetricCross_inner,realMetric_inner,realMetric_inner,
    real_mfderiv g,real_mfderiv g]
  exact hh

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩


theorem volume_transfer (g : Diffeomorph C C M N ω) (hp : IsKahler p) (hq : IsKahler q)
    (h : realMetric hp = pullbackMetricCross (realMetric hq) (realDiffeomorph g)) :
    kahlerMetricVolume hp = kahlerMetricVolume hq := by
  have he := map_riemannianVolumeMeasure_pullbackMetricCross (realMetric hq)
    (realDiffeomorph g) (by rw [ModelWithCorners.Boundaryless.boundary_eq_empty,measure_empty])
    (by rw [ModelWithCorners.Boundaryless.boundary_eq_empty,measure_empty])
  rw [← h] at he
  rw [kahlerMetricVolume,kahlerMetricVolume,← he,integral_const,integral_const,
    measureReal_def,measureReal_def,Measure.map_apply (realDiffeomorph g).continuous.measurable
      MeasurableSet.univ,preimage_univ]

theorem biholoPull_volume (g : Diffeomorph C C M N ω) (hq : IsKahler q) :
    kahlerMetricVolume (biholoPull_kahler g hq) = kahlerMetricVolume hq :=
  volume_transfer g _ _ (realMetric_transfer g _ _ fun e f _ hz hx ↦ biholoPull_eval g q e f hz hx)

end KAWA
