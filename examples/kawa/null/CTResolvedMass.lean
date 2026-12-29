module

public import CTAnalyticNull
public import CTNormalAnalytic
public import CTNormalDensityAnalytic
public import SectionPullEndpoint

/-! # Signed pullback integrals, exceptional sets and entire holomorphic images

All integrals below are on the source. No identification with integration
on the image, and no existence of resolutions, enters the definitions.
-/

public section
noncomputable section
namespace KAWA.CT
open Filter Set Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold Topology ContDiff

set_option maxHeartbeats 1400000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {m n : ℕ} {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) Y] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ,Fin m → ℂ) ω Y] [IsManifold 𝓘(ℂ,Fin n → ℂ) ω X]
  [T2Space Y] [CompactSpace Y] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)} {b : ↥(closedForms m Y)}
  {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "P" => (Fin m → ℂ)
local notation "Q" => (Fin n → ℂ)
local notation "F" => C^ω⟮𝓘(ℂ,P), Y; 𝓘(ℂ,Q), X⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel m) Y (realMetric h)

variable [PreconnectedSpace Y]

/-- A proper analytic subset is negligible for every smooth metric.
This applies also to signed classes without a semipositivity hypothesis. -/
theorem topPower_away (hb : IsKahler b) (q : ↥(closedForms m Y))
    {D : Set Y} (hd : IsAnalyticSubvariety P D) (hne : D ≠ univ) :
    (m.factorial : ℝ) * (∫ z in Dᶜ, relativeDet hb q z ∂μ(hb)) =
      topPowerIntegral hb q := by
  have ha : ∀ᵐ z ∂μ(hb), z ∈ Dᶜ := analytic_ae_compl hb hd (dense_compl_analytic hd hne)
  rw [Measure.restrict_eq_self_of_ae_mem ha]
  rfl

omit [T2Space X] [CompactSpace X] in
theorem ae_immersive (hb : IsKahler b) (f : F) {y : Y}
    (hy : Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f y)) :
    ∀ᵐ z ∂μ(hb), Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f z) := by
  have ha := analytic_noninjective_mfderiv f
  have hn : {z | ¬Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f z)} ≠ univ := by
    intro h
    exact (show y ∈ {z | ¬Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f z)} by rw [h]; trivial) hy
  exact (analytic_ae_compl hb ha (dense_compl_analytic ha hn)).mono fun _ h ↦ not_not.mp h

omit [T2Space X] [CompactSpace X] in
/-- Remove both an exceptional set and all points of rank loss, and change
both the background metric and the representative of the class. -/
theorem immersed_integral (hb : IsKahler b) {q : ↥(closedForms m Y)} (hq : IsKahler q)
    (f : F) {y : Y} (hy : Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f y))
    {D : Set Y} (hd : IsAnalyticSubvariety P D) (hne : D ≠ univ)
    {β : ↥(closedForms n X)} (hc : classOf n X α = classOf n X β) :
    (m.factorial : ℝ) *
      (∫ z in {z | z ∉ D ∧ Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f z)},
        relativeDet hb (holomorphicPull f α) z ∂μ(hb)) =
    topPowerIntegral hq (holomorphicPull f β) := by
  have ha := analytic_ae_compl hb hd (dense_compl_analytic hd hne)
  rw [Measure.restrict_eq_self_of_ae_mem (s := {z | z ∉ D ∧
    Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f z)}) (ha.and (ae_immersive hb f hy))]
  refine (topPowerIntegral_independent hb hq (holomorphicPull f α)).trans
    (topPowerIntegral_eq_of_class_eq hq ?_)
  rw [← holomorphicPullClass_apply,← holomorphicPullClass_apply,hc]

/-- Even a critical value belongs to the singular set. Only one
immersion point somewhere on the source is required. -/
theorem image_singular_of_top_zero (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T)
    (ht : 0 < T) (hb : IsKahler b) (f : F) {y : Y}
    (hy : Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f y))
    (hα : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp)
    (hz : topPowerIntegral hb (holomorphicPull f α) = 0) :
    range f ⊆ singularitySet w T := by
  rintro _ ⟨z,rfl⟩
  have hsub : {z | Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f z)} ⊆ f ⁻¹' singularitySet w T :=
    fun _ h ↦ mem_singularitySet_of_endpoint_pullback_zero hp hw ht hb f hα hz h
  exact closure_minimal hsub ((isClosed_singularitySet w T).preimage f.contMDiff.continuous)
    (dense_injective_mfderiv f hy z)

theorem image_singular_of_vanishing (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T)
    (ht : 0 < T) (hb : IsKahler b) (f : F) {y : Y}
    (hy : Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f y))
    (hα : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp)
    {D : Set Y} (hd : IsAnalyticSubvariety P D) (hne : D ≠ univ)
    (hz : (m.factorial : ℝ) * (∫ z in Dᶜ, relativeDet hb (holomorphicPull f α) z ∂μ(hb)) = 0) :
    range f ⊆ singularitySet w T := by
  rw [topPower_away hb _ hd hne] at hz
  exact image_singular_of_top_zero hp hw ht hb f hy hα hz

end KAWA.CT
