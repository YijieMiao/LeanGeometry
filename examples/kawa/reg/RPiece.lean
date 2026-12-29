module

public import RJacobian
public import RChartIntegral

/-! # Integrating a measurable piece through a local lift

The absolute Jacobian comes from the coordinate change. No sign is
discarded from the density of the ambient closed form.
-/

public section
noncomputable section
namespace KAWA.CT
open MeasureTheory DifferentialGeometry Set Filter IsManifold
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.Measure
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {m n : ℕ} {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) Y] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ,Fin m → ℂ) ω Y] [IsManifold 𝓘(ℂ,Fin n → ℂ) ω X]
local notation "P" => (Fin m → ℂ)
local notation "Q" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin m)
local notation "J" => realEuclideanModel m
local notation "e" => euclideanModelEquiv m
local notation "F" => C^ω⟮𝓘(ℂ,P), Y; 𝓘(ℂ,Q), X⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure J Y (realMetric h)
local notation "ν" => modelHaar («E» := E)

@[expose] def sheet (a : Y) (τ : P → P) (s : Set E) : Set Y :=
  (extChartAt J a).symm '' (realChange τ '' s)

/-- A lift in a chart, specified just by differentiability, injectivity
and the local identity of the ambient maps. -/
@[expose] def Lifts (f : F) (g : P → X) (s : Set E) (a : Y) (τ : P → P) : Prop :=
  InjOn (realChange τ) s ∧ ∀ z ∈ s, DifferentiableAt ℂ τ ((e).symm z) ∧
    τ ((e).symm z) ∈ (chartAt P a).target ∧
    g =ᶠ[𝓝 ((e).symm z)] (f ∘ (chartAt P a).symm) ∘ τ

variable [T2Space Y] [CompactSpace Y] {b : ↥(closedForms m Y)}

theorem sheet_integral (hb : IsKahler b) (α : ↥(closedForms n X))
    {f : F} {g : P → X} {a : Y} {τ : P → P} {s : Set E}
    (hs : @MeasurableSet E (borel E) s) (h : Lifts f g s a τ)
    (φ : ℝ → ℝ) (hc : Continuous φ) (hh : ∀ u v : ℝ, 0 ≤ u → φ (u*v) = u * φ v) :
    @MeasurableSet Y (borel Y) (sheet a τ s) ∧ IntegrableOn (fun z ↦ φ (paramTop α g z)) s ν ∧
    (∫ y in sheet a τ s, φ (relativeDet hb (holomorphicPull f α) y) ∂μ(hb)) =
      ∫ z in s, φ (paramTop α g z) ∂ν := by
  have htgt : realChange τ '' s ⊆ (extChartAt J a).target := by
    rintro _ ⟨z,hz,rfl⟩
    rw [extChartAt_target]
    refine ⟨?_, ⟨τ ((e).symm z), rfl⟩⟩
    change (e).symm ((e) (τ ((e).symm z))) ∈ (chartAt P a).target
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (h.2 z hz).2.1
  let H : Y → ℝ := relativeDet hb (holomorphicPull f α)
  have hF : Continuous (fun y ↦ φ (H y)) := hc.comp (continuous_relativeDet hb _)
  have hd : ∀ z ∈ s, HasFDerivWithinAt (realChange τ)
      (fderiv ℝ (realChange τ) z) s z :=
    fun z hz ↦ (realChange_diff (h.2 z hz).1).hasFDerivAt.hasFDerivWithinAt
  have hm := measurable_image_of_fderivWithin hs hd h.1
  have hi := chart_integrable_density_mul hb a hm htgt hF
  let D := fun z ↦ chartDensityOnE (realMetric hb) a z
  let B := fun z ↦ D z * φ (H ((extChartAt J a).symm z))
  have he : EqOn (fun z ↦ |(fderiv ℝ (realChange τ) z).det| • B (realChange τ z))
      (fun z ↦ φ (paramTop α g z)) s := by
    intro z hz
    obtain ⟨hz₁,hz₂,hz₃⟩ := h.2 z hz
    have ht := htgt (mem_image_of_mem (realChange τ) hz)
    have hD : 0 ≤ D (realChange τ z) := Real.sqrt_nonneg _
    change |(fderiv ℝ (realChange τ) z).det| * (D (realChange τ z) *
      φ (H ((extChartAt J a).symm (realChange τ z)))) = φ (paramTop α g z)
    rw [paramTop_change α f a hz₁ hz₂ hz₃, ← chartDensity_mul_relative hb _ a ht,
      hh _ _ (abs_nonneg _), hh _ _ hD]
  refine ⟨measurableSet_chart_symm_image a hm htgt,
    ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul ν hs hd h.1 B).mp hi).congr_fun he hs, ?_⟩
  exact (chart_integral_density_mul hb a hm htgt hF).trans
    ((integral_image_eq_integral_abs_det_fderiv_smul ν hs hd h.1 B).trans
      (setIntegral_congr_fun hs he))

#print axioms sheet_integral
end KAWA.CT
