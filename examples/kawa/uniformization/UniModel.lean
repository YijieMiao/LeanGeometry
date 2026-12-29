module

public import LeanGeometry.Geometry.Kahler.GlobalPotential
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Interchanging the two complex dimension-one models

Evaluate a singleton-indexed vector at its only index and invert by the
constant vector. Postcomposition transports the full atlas. If a second
scalar atlas is already given, only the preferred chart values on their
common sources need to agree.
-/

public section
noncomputable section
namespace KAWA.Uni
open Set Filter IsManifold
open scoped Topology Manifold ContDiff
local notation "V" => (Fin 1 → ℂ)
local notation "J" => 𝓘(ℂ,V)
local notation "C" => 𝓘(ℂ)
set_option maxHeartbeats 1100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

@[expose] def scalar : V ≃L[ℂ] ℂ where
  toFun z := z 0
  invFun z _ := z
  left_inv z := funext fun i ↦ congrArg z (Subsingleton.elim 0 i)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_apply _
  continuous_invFun := continuous_pi fun _ ↦ continuous_id

theorem scalar_apply (z : V) : scalar z = z 0 := rfl

theorem scalar_symm_apply (z : ℂ) : scalar.symm z = fun _ ↦ z := rfl

variable (M : Type*) [TopologicalSpace M] [ChartedSpace V M]

/-- The transported atlas. No global scalar chart instance is introduced. -/
@[expose, instance_reducible] def scalarCharted : ChartedSpace ℂ M where
  atlas := range (fun e : Chart 1 M ↦ e.val.transHomeomorph scalar.toHomeomorph)
  chartAt x := (chartAt V x).transHomeomorph scalar.toHomeomorph
  mem_chart_source x := mem_chart_source V x
  chart_mem_atlas x := ⟨achart V x,rfl⟩

variable [IsManifold J ω M]

theorem scalarManifold :
    letI := scalarCharted M
    IsManifold C ω M := by
  let := scalarCharted M
  apply isManifold_of_contDiffOn
  intro e f he hf z hz
  obtain ⟨a,rfl⟩ := he
  obtain ⟨b,rfl⟩ := hf
  have ha : scalar.symm z ∈ a.val.target := hz.1.1
  have hb : a.val.symm (scalar.symm z) ∈ b.val.source := hz.1.2
  have hc := chart_change_contDiffAt a b ha hb
  have hd : ContDiffAt ℂ ω (scalar ∘ (a.val.symm.trans b.val) ∘ scalar.symm) z :=
    scalar.toContinuousLinearMap.contDiff.contDiffAt.comp z
      (hc.comp z scalar.symm.toContinuousLinearMap.contDiff.contDiffAt)
  exact hd.contDiffWithinAt

section Both

variable [ChartedSpace ℂ M]

/-- Only values on overlaps of the actual two preferred charts are compared. -/
@[expose] def compatible : Prop :=
  ∀ x y : M, y ∈ (chartAt V x).source → y ∈ (chartAt ℂ x).source →
    chartAt ℂ x y = chartAt V x y 0

variable [IsManifold C ω M]

theorem to_scalar_smooth (hc : compatible M) : ContMDiff J C ω (@id M) := by
  intro x
  let e := chartAt V x
  let f := chartAt ℂ x
  have he := subset_maximalAtlas (I := J) (n := ω) (chart_mem_atlas V x)
  have hf := subset_maximalAtlas (I := C) (n := ω) (chart_mem_atlas ℂ x)
  have hx : x ∈ e.source := mem_chart_source _ _
  have hy : x ∈ f.source := mem_chart_source _ _
  have ht : scalar (e x) ∈ f.target := by
    rw [scalar_apply,← hc x x hx hy]
    exact f.map_source hy
  apply ((contMDiffAt_symm_of_mem_maximalAtlas hf ht).comp x
    ((contMDiffAt_iff_contDiffAt.mpr scalar.toContinuousLinearMap.contDiff.contDiffAt).comp x
      (contMDiffAt_of_mem_maximalAtlas he hx))).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx,f.open_source.mem_nhds hy] with y h₁ h₂
  change y = f.symm (scalar (chartAt V x y))
  rw [scalar_apply,← hc x y h₁ h₂]
  exact (f.left_inv h₂).symm

theorem from_scalar_smooth (hc : compatible M) : ContMDiff C J ω (@id M) := by
  intro x
  let e := chartAt V x
  let f := chartAt ℂ x
  have he := subset_maximalAtlas (I := J) (n := ω) (chart_mem_atlas V x)
  have hf := subset_maximalAtlas (I := C) (n := ω) (chart_mem_atlas ℂ x)
  have hx : x ∈ e.source := mem_chart_source _ _
  have hy : x ∈ f.source := mem_chart_source _ _
  have heq (y : M) (h₁ : y ∈ e.source) (h₂ : y ∈ f.source) :
      scalar.symm (f y) = e y :=
    (congrArg scalar.symm (hc x y h₁ h₂)).trans (scalar.symm_apply_apply (e y))
  have ht : scalar.symm (f x) ∈ e.target := by
    rw [heq x hx hy]
    exact e.map_source hx
  apply ((contMDiffAt_symm_of_mem_maximalAtlas he ht).comp x
    ((contMDiffAt_iff_contDiffAt.mpr scalar.symm.toContinuousLinearMap.contDiff.contDiffAt).comp x
      (contMDiffAt_of_mem_maximalAtlas hf hy))).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx,f.open_source.mem_nhds hy] with y h₁ h₂
  change y = e.symm (scalar.symm (f y))
  rw [heq y h₁ h₂,e.left_inv h₁]

@[expose] def changeModel (hc : compatible M) : Diffeomorph J C M M ω where
  toEquiv := Equiv.refl _
  contMDiff_toFun := to_scalar_smooth M hc
  contMDiff_invFun := from_scalar_smooth M hc

end Both

omit [IsManifold J ω M] in
theorem scalar_compatible :
    letI := scalarCharted M
    compatible M := by
  let := scalarCharted M
  exact fun _ _ _ _ ↦ rfl

@[expose] def scalarEquiv :
    letI := scalarCharted M
    Diffeomorph J C M M ω := by
  let := scalarCharted M
  let : IsManifold C ω M := scalarManifold M
  exact changeModel M (scalar_compatible M)

variable {M}
variable {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold J ω N]
  [ChartedSpace ℂ N] [IsManifold C ω N]

/-- Read a scalar-model biholomorphism with respect to the vector models. -/
@[expose] def convertScalar (hn : compatible N)
    (g : letI := scalarCharted M
         Diffeomorph C C M N ω) : Diffeomorph J J M N ω := by
  let := scalarCharted M
  let : IsManifold C ω M := scalarManifold M
  exact ((scalarEquiv M).trans g).trans (changeModel N hn).symm

theorem convertScalar_apply (hn : compatible N)
    (g : letI := scalarCharted M
         Diffeomorph C C M N ω) (x : M) :
    letI := scalarCharted M
    convertScalar hn g x = g x := rfl

end KAWA.Uni
