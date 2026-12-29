module

public import LeanGeometry.Geometry.Complex.ClosedForms
public import Mathlib.Topology.Covering.Quotient

/-!
# The atlas of a complex torus

For the quotient of the complex plane by a discrete group of translations
the changes of charts are locally translations. This provides the atlas in
KAWA Example 3.13, p. 24, before requiring compactness of the quotient.
-/

public section
noncomputable section
namespace KAWA.Torus
open Filter Set
open scoped Manifold ContDiff Topology
local notation "V" => (Fin 1 → ℂ)
variable (Λ : AddSubgroup ℂ) [DiscreteTopology Λ]

/-- The quotient projection in the one-dimensional model space. -/
@[expose] def projection (z : V) : ℂ ⧸ Λ := QuotientAddGroup.mk (z 0)

omit [DiscreteTopology Λ] in
theorem projection_surjective : Function.Surjective (projection Λ) := by
  intro x
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨fun _ ↦ z,rfl⟩

theorem projection_local : IsLocalHomeomorph (projection Λ) := by
  have hd : IsDiscrete (Λ : Set ℂ) := isDiscrete_iff_discreteTopology.mpr inferInstance
  have hq := (Λ.isAddQuotientCoveringMap_of_comm hd).isCoveringMap
  exact hq.isLocalHomeomorph.comp (Homeomorph.funUnique (Fin 1) ℂ).isLocalHomeomorph

instance instConnected : ConnectedSpace (ℂ ⧸ Λ) :=
  (projection_surjective Λ).connectedSpace (projection_local Λ).continuous

/-- All open local inverses of the canonical projection. -/
instance instCharted : ChartedSpace V (ℂ ⧸ Λ) where
  atlas := {e | ⇑e.symm = projection Λ}
  chartAt x := (projection_local Λ).localInverseAt ((projection_surjective Λ x).choose)
  mem_chart_source x := by
    have h := (projection_local Λ).apply_self_mem_localInverseAt_source
      (x := (projection_surjective Λ x).choose)
    rw [(projection_surjective Λ x).choose_spec] at h
    exact h
  chart_mem_atlas x := (projection_local Λ).localInverseAt_symm _

theorem chart_symm (e : Chart 1 (ℂ ⧸ Λ)) : ⇑e.val.symm = projection Λ := e.property

/-- On the overlap of two charts their local sections differ by a fixed period. -/
theorem transition (e f : Chart 1 (ℂ ⧸ Λ)) (z : V) (hz : z ∈ e.val.target)
    (h : e.val.symm z ∈ f.val.source) :
    ∃ a ∈ Λ, f.val ∘ e.val.symm =ᶠ[𝓝 z] fun y ↦ y + (fun _ ↦ a) := by
  let g := f.val ∘ e.val.symm
  let d := fun y : V ↦ g y 0 - y 0
  have hs : ∀ᶠ y in 𝓝 z, e.val.symm y ∈ f.val.source :=
    (e.val.continuousAt_symm hz).eventually (f.val.open_source.mem_nhds h)
  have hd (y : V) (hy : e.val.symm y ∈ f.val.source) : d y ∈ Λ := by
    apply (QuotientAddGroup.eq_iff_sub_mem (N := Λ) (x := g y 0) (y := y 0)).mp
    change projection Λ (g y) = projection Λ y
    rw [← chart_symm Λ f, ← show e.val.symm y = f.val.symm y by
      rw [chart_symm,chart_symm]]
    exact f.val.left_inv hy
  have hc : ContinuousAt g z :=
    (f.val.continuousAt h).comp (e.val.continuousAt_symm hz)
  have hdc : ContinuousAt d z :=
    ((continuous_apply (0 : Fin 1)).continuousAt.comp hc).sub (continuous_apply _).continuousAt
  have hl : IsDiscrete (Λ : Set ℂ) := isDiscrete_iff_discreteTopology.mpr inferInstance
  have ht : Tendsto d (𝓝 z) (𝓝[(Λ : Set ℂ)] (d z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hdc,hs.mono hd⟩
  rw [hl.nhdsWithin _ (hd z h)] at ht
  refine ⟨d z,hd z h,?_⟩
  filter_upwards [tendsto_pure.mp ht] with y hy
  funext i
  rw [Subsingleton.elim i 0]
  exact (sub_eq_iff_eq_add'.mp hy)

instance instManifold : IsManifold 𝓘(ℂ, V) ω (ℂ ⧸ Λ) := by
  apply isManifold_of_contDiffOn
  intro e f he hf z hz
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℂ ω (f ∘ e.symm) z
  obtain ⟨a,_,ha⟩ := transition Λ ⟨e,he⟩ ⟨f,hf⟩ z hz.1.1 hz.1.2
  exact (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq ha

/-- The differential of every transition is the identity. -/
theorem «change» (e f : Chart 1 (ℂ ⧸ Λ)) (z : V) (hz : z ∈ e.val.target)
    (h : e.val.symm z ∈ f.val.source) (v : V) :
    fderiv ℂ (f.val ∘ e.val.symm) z v = v := by
  obtain ⟨a,_,ha⟩ := transition Λ e f z hz h
  have hd := (hasFDerivAt_id (𝕜 := ℂ) z).add_const (fun _ ↦ a)
  rw [ha.fderiv_eq]
  exact congrArg (fun L : V →L[ℂ] V ↦ L v) hd.fderiv

end KAWA.Torus
