import DiscTransfer
import UniAbelianCover
import UniModel

/-! # Analytic lifting in the complex disk quotient atlas

Every section chart yields a local analytic lift. Conversely, the
quotient projection is analytic near every point of the disk by taking
a chart with prescribed center upstairs.
-/

noncomputable section
namespace KAWA.Uni
open Set Filter IsManifold KAWA.Disc
open scoped Topology Manifold ContDiff
local notation "V" => (Fin 1 → ℂ)
local notation "J" => 𝓘(ℂ,V)
local notation "C" => 𝓘(ℂ)
set_option maxHeartbeats 1100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable (Γ : Type*) [Group Γ] [MulAction Γ Domain] [ContinuousConstSMul Γ Domain]
  [ProperlyDiscontinuousSMul Γ Domain] [IsCancelSMul Γ Domain]
  [IsManifold J ω (Surface Γ)]

theorem disk_mk :
    ContMDiff C J ω (fun x : ↥unitOpenDisk ↦ (Quotient.mk (MulAction.orbitRel Γ Domain) x : Surface Γ)) := by
  intro x
  let e := ((quotient_local Γ).localInverseAt x).trans inclusion
  have he : e ∈ atlas V (Surface Γ) := by
    refine ⟨fun _ hy ↦ hy.1,?_⟩
    exact congrArg (fun f : Domain → Surface Γ ↦ f ∘ inclusion.symm)
      ((quotient_local Γ).localInverseAt_symm x)
  have hx : inclusion x ∈ e.target := by
    refine ⟨inclusion.map_source (mem_univ _),?_⟩
    rw [mem_preimage,inclusion.left_inv (mem_univ _)]
    exact (quotient_local Γ).self_mem_localInverseAt_target
  have ht := contMDiffAt_symm_of_mem_maximalAtlas
    (subset_maximalAtlas (I := J) (n := ω) he) hx
  have hd : ContMDiffAt C J ω (fun a : ↥unitOpenDisk ↦ inclusion a) x :=
    (contMDiffAt_iff_contDiffAt.mpr scalar.symm.toContinuousLinearMap.contDiff.contDiffAt).comp
      x (contMDiff_subtype_val (U := unitOpenDisk) x)
  apply (ht.comp x hd).congr_of_eventuallyEq
  filter_upwards with y
  rw [Function.comp_apply,show ⇑e.symm =
    Quotient.mk (MulAction.orbitRel Γ Domain) ∘ inclusion.symm from he.2,
    Function.comp_apply,inclusion.left_inv (mem_univ _)]

theorem disk_section (y : Surface Γ) :
    ∃ s : Surface Γ → ↥unitOpenDisk, ContMDiffAt J C ω s y ∧
      ∀ᶠ z in 𝓝 y, Quotient.mk (MulAction.orbitRel Γ Domain) (s z) = z := by
  let e := achart V y
  have hy : y ∈ e.val.source := mem_chart_source _ _
  have hd := contMDiffAt_of_mem_maximalAtlas
    (subset_maximalAtlas (I := J) (n := ω) e.property) hy
  let s : Surface Γ → ↥unitOpenDisk := fun z ↦ inclusion.symm (e.val z)
  have hp {z} (hz : z ∈ e.val.source) : (s z : ℂ) = scalar (e.val z) :=
    congrFun (inclusion.right_inv (e.property.1 (e.val.map_source hz))) 0
  refine ⟨s,?_,?_⟩
  · let a := chartAt ℂ (s y)
    have ha : s y ∈ a.source := mem_chart_source _ _
    have ht : scalar (e.val y) ∈ a.target := by
      rw [← hp hy]
      exact a.map_source ha
    have hs : ContinuousAt s y :=
      (inclusion.continuousAt_symm (e.property.1 (e.val.map_source hy))).comp
        (e.val.continuousAt hy)
    apply ((contMDiffAt_symm_of_mem_maximalAtlas
      (subset_maximalAtlas (I := C) (n := ω) (chart_mem_atlas ℂ (s y))) ht).comp y
      ((contMDiffAt_iff_contDiffAt.mpr scalar.toContinuousLinearMap.contDiff.contDiffAt).comp
        y hd)).congr_of_eventuallyEq
    filter_upwards [e.val.open_source.mem_nhds hy,
      hs.eventually (a.open_source.mem_nhds ha)] with z hz hz'
    change s z = a.symm (scalar (e.val z))
    rw [← hp hz]
    exact (a.left_inv hz').symm
  · filter_upwards [e.val.open_source.mem_nhds hy] with z hz
    have h := e.val.left_inv hz
    rw [Disc.chart_symm Γ e] at h
    exact h

end KAWA.Uni
