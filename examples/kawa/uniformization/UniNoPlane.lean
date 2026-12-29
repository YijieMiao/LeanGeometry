/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
import UniPlanePeriods
import UniWinding
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# A Riemann surface of genus at least two cannot have a planar universal cover

The transfer of the three periods to the deck group is adapted from
Will (Ziang) Li, RiemannDynamics b3fa37cc0f18a23ea66b654ea3f73eb472129010,
Uniformization/GenusHyperbolic.lean. Here the analytic structure is arbitrary.
The rank bound is applied in the real span of the period subgroup, so it
also works without a compactness hypothesis on the base.
-/

noncomputable section
namespace KAWA.Uni
open Set RiemannDynamics
open scoped Manifold ContDiff
set_option maxHeartbeats 1100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

/-- The real span of a discrete subgroup of the plane has dimension at most two,
so no integral linear image can have rank three. -/
theorem no_plane_lattice_surjection (L : Submodule ℤ ℂ) [DiscreteTopology L]
    (ν : ↥L →ₗ[ℤ] (Fin 3 → ℤ)) : ¬ Function.Surjective ν := by
  intro hν
  have hd : DiscreteTopology (Submodule.span ℤ (L : Set ℂ)) := by
    rw [Submodule.span_eq]
    infer_instance
  have he := Real.finrank_eq_int_finrank_of_discrete hd
  rw [Set.finrank, Set.finrank, Submodule.span_eq] at he
  have hr : Module.finrank ℤ ↥L ≤ 2 := by
    rw [← he, ← Complex.finrank_real_complex]
    exact Submodule.finrank_le _
  have hle := ν.finrank_range_le
  rw [LinearMap.range_eq_top.mpr hν, finrank_top, Module.finrank_pi,
    Fintype.card_fin] at hle
  omega

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- Three jointly surjective winding characters exclude the plane as universal cover. -/
theorem no_plane_of_surjection [T2Space X] [ConnectedSpace X] (x : X)
    (h : ∃ μ : Path.Homotopic.Quotient x x → (Fin 3 → ℤ),
      (∀ a b, μ (a.trans b) = μ a + μ b) ∧ Function.Surjective μ) :
    ¬ Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (PathCover x) ℂ ω) := by
  rintro ⟨E⟩
  obtain ⟨μ,hμadd,hμsurj⟩ := h
  obtain ⟨Λ,hd,ψ,hadd,hinj,_,hr⟩ := deck_periods x E
  let L := Λ.toIntSubmodule
  have : DiscreteTopology ↥L := hd
  have hset : (L : Set ℂ) = Set.range ψ := (AddSubgroup.coe_toIntSubmodule Λ).trans hr
  have hmemL (z : ℂ) : z ∈ L ↔ z ∈ Set.range ψ := by
    rw [← SetLike.mem_coe,hset]
  have hLmem : ∀ y : ↥L, ∃ γ, ψ γ = (y : ℂ) := fun y ↦ (hmemL y).mp y.2
  choose γof hγof using hLmem
  have hνadd : ∀ a b : ↥L, μ (γof (a + b)) = μ (γof a) + μ (γof b) := by
    intro a b
    have h₁ : ψ (γof (a + b)) = ψ ((γof a).trans (γof b)) := by
      rw [hγof, hadd, hγof, hγof]
      rfl
    rw [hinj h₁, hμadd]
  let ν : ↥L →ₗ[ℤ] (Fin 3 → ℤ) :=
    (AddMonoidHom.mk' (fun a : ↥L ↦ μ (γof a)) hνadd).toIntLinearMap
  apply no_plane_lattice_surjection L ν
  intro v
  obtain ⟨γ,rfl⟩ := hμsurj v
  have hγL : ψ γ ∈ L := (hmemL (ψ γ)).mpr ⟨γ,rfl⟩
  exact ⟨⟨ψ γ,hγL⟩,congrArg μ (hinj (hγof ⟨ψ γ,hγL⟩))⟩

/-- For any analytic structure on a space homeomorphic to the closed
orientable surface of genus at least two, the path cover is not biholomorphic to ℂ. -/
theorem genus_no_plane {g : ℕ} [NeZero g] (e : X ≃ₜ GenusSurface g) (hg : 2 ≤ g) :
    ¬ Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (PathCover (e.symm (vertexPoint g))) ℂ ω) := by
  let : T2Space X := e.isEmbedding.t2Space
  let : ConnectedSpace X := e.symm.surjective.connectedSpace e.symm.continuous
  exact no_plane_of_surjection _ (genus_surjection e hg)

end KAWA.Uni
