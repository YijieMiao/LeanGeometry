module

public import RPiece
public import RPartition
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Comparison with a complex differentiable lift into a compact manifold

Subdivision into preferred charts is internal. The lift may meet arbitrarily
many coordinate neighbourhoods, and it need not extend across the missing set.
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

/-- Lift of a parameter piece before choosing any charts of the source. -/
@[expose] def ParameterLift (f : F) (g : P → X) (s : Set E) (l : P → Y) : Prop :=
  InjOn (l ∘ (e).symm) s ∧ ∀ z ∈ s,
    MDifferentiableAt 𝓘(ℂ,P) 𝓘(ℂ,P) l ((e).symm z) ∧
    g =ᶠ[𝓝 ((e).symm z)] f ∘ l

variable [T2Space Y] [CompactSpace Y] {b : ↥(closedForms m Y)}

theorem integral_lift (hb : IsKahler b) (α : ↥(closedForms n X))
    {f : F} {g : P → X} {l : P → Y} {s : Set E}
    (hs : @MeasurableSet E (borel E) s) (h : ParameterLift f g s l)
    (φ : ℝ → ℝ) (hc : Continuous φ) (hh : ∀ u v : ℝ, 0 ≤ u → φ (u*v) = u * φ v) :
    @MeasurableSet Y (borel Y) ((l ∘ (e).symm) '' s) ∧
    IntegrableOn (fun z ↦ φ (paramTop α g z)) s ν ∧
    (∫ y in (l ∘ (e).symm) '' s, φ (relativeDet hb (holomorphicPull f α) y) ∂μ(hb)) =
      ∫ z in s, φ (paramTop α g z) ∂ν := by
  let L : E → Y := l ∘ (e).symm
  have hl : ContinuousOn L s := fun z hz ↦
    ((h.2 z hz).1.continuousAt.comp (e).symm.continuous.continuousAt).continuousWithinAt
  obtain ⟨k,a,S,hm,hp,hu,ha⟩ := chart_partition hs hl
  have hsub (i : Fin k) : S i ⊆ s := hu ▸ subset_iUnion S i
  let τ (i : Fin k) := (chartAt P (a i)) ∘ l
  have ht (i : Fin k) : Lifts f g (S i) (a i) (τ i) := by
    refine ⟨fun x hx y hy hxy ↦ h.1 (hsub i hx) (hsub i hy)
      ((chartAt P (a i)).injOn (ha i hx) (ha i hy) ((e).injective hxy)), ?_⟩
    intro z hz
    obtain ⟨hd,he⟩ := h.2 z (hsub i hz)
    have hz' : l ((e).symm z) ∈ (chartAt P (a i)).source := ha i hz
    have hd' := (mdifferentiable_of_mem_atlas (I := 𝓘(ℂ,P))
      (achart P (a i)).property).mdifferentiableAt hz'
    refine ⟨mdifferentiableAt_iff_differentiableAt.mp (hd'.comp _ hd),
      (chartAt P (a i)).map_source hz',he.trans ?_⟩
    filter_upwards [hd.continuousAt.preimage_mem_nhds
      ((chartAt P (a i)).open_source.mem_nhds hz')] with w hw
    exact congrArg f ((chartAt P (a i)).left_inv hw).symm
  let A (i : Fin k) := L '' S i
  have hsht (i : Fin k) : sheet (a i) (τ i) (S i) = A i := by
    rw [sheet,image_image]
    apply Set.image_congr
    intro z hz
    change (chartAt P (a i)).symm ((e).symm ((e) (τ i ((e).symm z)))) = L z
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (chartAt P (a i)).left_inv (ha i hz)
  have hpart (i : Fin k) := sheet_integral hb α (hm i) (ht i) φ hc hh
  simp only [hsht] at hpart
  have hdis : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have heq : y = x := h.1 (hsub j hy) (hsub i hx) he
    exact disjoint_left.mp (hp hij) hx (heq ▸ hy)
  have him : L '' s = ⋃ i, A i := by rw [← hu,image_iUnion]
  have hi : Integrable (fun y ↦ φ (relativeDet hb (holomorphicPull f α) y)) μ(hb) :=
    integrable_of_continuous_riemannianVolumeMeasure (realMetric hb)
    (hc.comp (continuous_relativeDet hb (holomorphicPull f α)))
  refine ⟨him.symm ▸ MeasurableSet.iUnion (fun i ↦ (hpart i).1),?_,?_⟩
  · rw [← hu,integrableOn_finite_iUnion]
    exact fun i ↦ (hpart i).2.1
  · rw [him, integral_iUnion_fintype (fun i ↦ (hpart i).1) hdis (fun _ ↦ hi.integrableOn),
      ← hu, integral_iUnion_fintype hm hp (fun i ↦ (hpart i).2.1)]
    exact Finset.sum_congr rfl fun i _ ↦ (hpart i).2.2

end KAWA.CT
