module

public import RResolution
public import RAtlas

/-! # The regular-part integral and its comparison with a resolution

The definition chooses a Borel partition in local complex-submanifold
charts. No map from a resolution enters this choice. Comparison proves
convergence, chart independence and invariance under change of class
representative whenever the stated geometric modification exists.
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

variable [CompactSpace X]

/-- KAWA §2.4, for powers of a closed real (1,1)-form. As with a Bochner
integral, summability must be proved before using this value. -/
@[expose] def regularIntegral (m : ℕ) (V : Set X) (α : ↥(closedForms n X)) : ℝ :=
  letI := ChartedSpace.secondCountable_of_sigmaCompact Q X
  let h := exists_regular_partition (n := n) m V
  let s := h.choose_spec.choose_spec.choose
  chartTotal α (fun i : ↥h.choose ↦ i.val.g) s

variable [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y] {b : ↥(closedForms m Y)}
  {V : Set X} {D : Set Y} {r : X → Y}

theorem integral_on_resolution (hb : IsKahler b) (α : ↥(closedForms n X))
    {f : F} (h : OverRegular V f D r) :
    regularIntegral m V α = topPowerIntegral hb (holomorphicPull f α) := by
  let := ChartedSpace.secondCountable_of_sigmaCompact Q X
  let H := exists_regular_partition (n := n) m V
  have hcount : H.choose.Countable := H.choose_spec.choose
  let : Countable ↥H.choose := hcount.to_subtype
  exact (regular_comparison hb α h H.choose_spec.choose_spec.choose_spec).2.2.2

/-- Absolute convergence and independence for every chart partition.
The index set may be empty. -/
theorem integral_every_partition (hb : IsKahler b) (α : ↥(closedForms n X))
    {f : F} (h : OverRegular V f D r) {ι : Type*} [Countable ι]
    {p : ι → RegularPatch (n := n) m V} {s : ι → Set E} (hp : PartitionsRegular p s) :
    (∀ i, IntegrableOn (paramTop α (p i).g) (s i) ν) ∧
    Summable (fun i ↦ ∫ z in s i, ‖paramTop α (p i).g z‖ ∂ν) ∧
    HasSum (fun i ↦ (m.factorial : ℝ) * ∫ z in s i, paramTop α (p i).g z ∂ν)
      (regularIntegral m V α) := by
  obtain ⟨hi,ha,hs,he⟩ := regular_comparison hb α h hp
  rw [integral_on_resolution hb α h,← he]
  exact ⟨hi,ha,hs.hasSum.mul_left _⟩

theorem regularIntegral_class (hb : IsKahler b)
    {α β : ↥(closedForms n X)} {f : F} (h : OverRegular V f D r)
    (hc : classOf n X α = classOf n X β) :
    regularIntegral m V α = regularIntegral m V β := by
  rw [integral_on_resolution hb α h, integral_on_resolution hb β h]
  apply topPowerIntegral_eq_of_class_eq
  rw [← holomorphicPullClass_apply,← holomorphicPullClass_apply,hc]

variable [T2Space X]

/-- The entire subvariety, including all omitted singular points, belongs
to the flow singularity set when the intrinsic endpoint integral vanishes. -/
theorem singular_of_regular_zero {p α : ↥(closedForms n X)}
    {w : ℝ → ↥(closedForms n X)} {T : ℝ}
    (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T) (ht : 0 < T)
    (hb : IsKahler b) {f : F} (h : OverRegular V f D r)
    (hα : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp)
    (hz : regularIntegral m V α = 0) :
    V ⊆ singularitySet w T := by
  obtain ⟨y,hy⟩ := Set.nonempty_compl.mpr h.proper_set
  rw [← h.image]
  exact image_singular_of_top_zero hp hw ht hb f (immersion_off_exceptional h hy)
    hα ((integral_on_resolution hb α h).symm.trans hz)

end KAWA.CT
