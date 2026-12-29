module

public import RLift
public import RSheets

/-! # Signed integration with multiplicity over countably many pieces

Each change of coordinates and each equality of sheet integrals is derived
from complex differentiability. All exceptional fibres lie in a proper
analytic subset of the compact source. No measure on the singular part of
the image is used.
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

variable {ι : Type*}

/-- The chart series uses the ambient representative and the parameter maps
only. Use the summability theorem below before interpreting the total. -/
@[expose] def chartTotal (α : ↥(closedForms n X)) (g : ι → P → X)
    (s : ι → Set E) : ℝ :=
  (m.factorial : ℝ) * ∑' i, ∫ z in s i, paramTop α (g i) z ∂ν

variable [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y] [Countable ι]
  {b : ↥(closedForms m Y)} {d : ℕ} {g : ι → (Fin m → ℂ) → X} {s : ι → Set (EuclideanSpace ℂ (Fin m))}

/-- Substitution for positive homogeneous functions of the signed density.
Taking the identity gives the signed integral, and the norm controls its
absolute convergence. -/
theorem degree_sum (hb : IsKahler b) (α : ↥(closedForms n X)) (f : F)
    (hd : 0 < d) (hs : ∀ i, @MeasurableSet E (borel E) (s i))
    (l : ι → Fin d → P → Y) (hl : ∀ i j, ParameterLift f (g i) (s i) (l i j))
    (hp : Pairwise (Function.onFun Disjoint (fun p : ι × Fin d ↦
      (l p.1 p.2 ∘ (e).symm) '' (s p.1))))
    {D : Set Y} (hD : IsAnalyticSubvariety P D) (hne : D ≠ univ)
    (ha : ∀ y ∉ D, ∃ i j, y ∈ (l i j ∘ (e).symm) '' (s i))
    (φ : ℝ → ℝ) (hc : Continuous φ) (hh : ∀ u v : ℝ, 0 ≤ u → φ (u*v) = u * φ v) :
    (∀ i, IntegrableOn (fun z ↦ φ (paramTop α (g i) z)) (s i) ν) ∧
    HasSum (fun i ↦ ∫ z in s i, φ (paramTop α (g i) z) ∂ν)
      ((∫ y, φ (relativeDet hb (holomorphicPull f α) y) ∂μ(hb)) / (d : ℝ)) := by
  have ht (i : ι) (j : Fin d) := integral_lift hb α (hs i) (hl i j) φ hc hh
  have hi : Integrable (fun y ↦ φ (relativeDet hb (holomorphicPull f α) y)) μ(hb) :=
    integrable_of_continuous_riemannianVolumeMeasure (realMetric hb)
      (hc.comp (continuous_relativeDet hb (holomorphicPull f α)))
  refine ⟨fun i ↦ (ht i ⟨0,hd⟩).2.1,
    hasSum_of_sheets hi hd (fun i j ↦ (l i j ∘ (e).symm) '' s i)
      (fun i j ↦ (ht i j).1) hp ?_ (fun i j ↦ (ht i j).2.2)⟩
  filter_upwards [analytic_ae_compl hb hD (dense_compl_analytic hD hne)] with y hy
  exact ha y hy

theorem degree_comparison (hb : IsKahler b) (α : ↥(closedForms n X)) (f : F)
    (hd : 0 < d) (hs : ∀ i, @MeasurableSet E (borel E) (s i))
    (l : ι → Fin d → P → Y) (hl : ∀ i j, ParameterLift f (g i) (s i) (l i j))
    (hp : Pairwise (Function.onFun Disjoint (fun p : ι × Fin d ↦
      (l p.1 p.2 ∘ (e).symm) '' (s p.1))))
    {D : Set Y} (hD : IsAnalyticSubvariety P D) (hne : D ≠ univ)
    (ha : ∀ y ∉ D, ∃ i j, y ∈ (l i j ∘ (e).symm) '' (s i)) :
    (∀ i, IntegrableOn (paramTop α (g i)) (s i) ν) ∧
    Summable (fun i ↦ ∫ z in s i, ‖paramTop α (g i) z‖ ∂ν) ∧
    Summable (fun i ↦ ∫ z in s i, paramTop α (g i) z ∂ν) ∧
    (d : ℝ) * chartTotal α g s = topPowerIntegral hb (holomorphicPull f α) := by
  have hid := degree_sum hb α f hd hs l hl hp hD hne ha id continuous_id (fun _ _ _ ↦ rfl)
  have hn := degree_sum hb α f hd hs l hl hp hD hne ha (fun v ↦ ‖v‖) continuous_norm
    (fun u v h ↦ by rw [norm_mul,Real.norm_eq_abs u,abs_of_nonneg h])
  refine ⟨hid.1,hn.2.summable,hid.2.summable,?_⟩
  have hsum : (∑' i, ∫ z in s i, paramTop α (g i) z ∂ν) =
      (∫ y, relativeDet hb (holomorphicPull f α) y ∂μ(hb)) / (d : ℝ) := hid.2.tsum_eq
  rw [chartTotal,hsum,mul_left_comm,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
  rfl

end KAWA.CT
