module

public import CTExterior
public import CTRegularTransitionBoundary
public import CTGerms
import Mathlib.Tactic.Positivity

/-! # Uniform exterior gluing after simultaneous principalization -/

public section
noncomputable section
namespace KAWA.CT
open Set Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ} {a : H11 n X}
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open scoped MatrixOrder ComplexOrder
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

variable {u v : X → WithBot ℝ} {c d ν : ℝ} {x : X}


/-- A uniform comparison near the boundary poles suffices for global pasting. -/
theorem exterior_of_comparison
    (hb : IsKahler b) (hn : IsNef n X (classOf n X p))
    (hc : 0 < c) (hd : 0 < d)
    {W : Set X} (ho : IsOpen W)
    (hu : ∀ x ∈ closure W, ContinuousAt u x) (hv : Continuous v)
    (hl : ∀ x ∈ W, UpperLeviAt b p c u x) (hg : ∀ x, UpperLeviAt b p d v x)
    {Z : Set X} (hZ : IsOpen Z) (hkz : frontier W ∩ {x | v x = ⊥} ⊆ Z)
    (hcmp : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x ∈ Z, ∀ r : ℝ, 0 ≤ r →
      u x ≤ scaledBranch τ r (v x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∃ (ρ : FunR) (ψ : X → WithBot ℝ),
        (∀ x, 0 < ρ x) ∧ Continuous ψ ∧ 0 < min c (τ^2*d) ∧
        (∀ x, UpperLeviAt b p (min c (τ^2*d)) ψ x) ∧
        (∀ x ∈ W, ψ x = max (u x) (scaledBranch τ (ρ x) (v x) + ↑C)) ∧
        (∀ x ∉ W, ψ =ᶠ[𝓝 x] fun y ↦ scaledBranch τ (ρ y) (v y) + ↑C) ∧
        (∀ x ∈ W, v x = ⊥ → u x ≠ ⊥ → ψ =ᶠ[𝓝 x] u) ∧
        ∀ x, ψ x = ⊥ ↔ v x = ⊥ ∧ (x ∈ W → u x = ⊥) := by
  obtain ⟨C,hC,L,hL,hsub,hcmp'⟩ := exists_boundary_shift (A := u) (B := v)
    (isClosed_frontier (s := W)).isCompact hZ
    (fun x hx ↦ hu x (frontier_subset_closure hx)) (fun _ _ ↦ hv.continuousAt)
    (fun x hx hz he ↦ hz (hkz ⟨hx,he⟩))
    hcmp
  refine ⟨C,hC,?_⟩
  filter_upwards [hcmp',self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hpos hsmall
  have ht0 : 0 < t := hpos
  have ht1 : t < 1 := hsmall
  obtain ⟨ρ,hρ,hρ'⟩ := nef_exterior hb hn hd hg ht0 ht1
  let B := fun x ↦ scaledBranch t (ρ x) (v x) + ↑C
  have hbc : Continuous B := continuous_iff_continuousAt.mpr fun x ↦
    continuousAt_add_finite (continuous_scaled hv ht0 ρ.contMDiff.continuous).continuousAt
      continuousAt_const
  have hbot (x : X) : B x = ⊥ ↔ v x = ⊥ := by
    simp only [B,scaledBranch,WithBot.add_eq_bot,or_iff_left WithBot.coe_ne_bot,
      WithBot.map_eq_bot_iff]
  have hbd (x : X) (hx : x ∈ frontier W) : ∀ᶠ y in 𝓝 x, max (u y) (B y) = B y :=
    (hL.eventually_mem (hsub hx)).mono fun y hy ↦ ht y hy (ρ y) (hρ y).le
  obtain ⟨ψ,hψ,hg',hi,he,hf⟩ := paste_upper hb ho (fun x hx ↦
    (hu x (subset_closure hx)).continuousWithinAt) hbc hl (fun x ↦ (hρ' x).constant C) hbd
  refine ⟨ρ,ψ,hρ,hψ,lt_min hc (by positivity),hg',hi,he,
    fun x hx h ↦ hf x hx ((hbot x).mpr h),?_⟩
  intro x
  by_cases hx : x ∈ W
  · rw [hi x hx, max_eq_bot, hbot x, and_comm]
    simp [hx]
  rw [(he x hx).eq_of_nhds,hbot x]
  simp [hx]

/-- CT p. 17 in the upper-test setting. One shift works for all small
scales. The global function is locally the prescribed interior potential
at each of its finite points on the exterior pole set. -/
theorem exterior_of_products {Y : Type*} [TopologicalSpace Y]
    {π : Y → X} (hp : IsProperMap π) (hs : Function.Surjective π)
    (hb : IsKahler b) (hn : IsNef n X (classOf n X p))
    (hc : 0 < c) (hd : 0 < d)
    {W : Set X} (ho : IsOpen W)
    (hu : ∀ x ∈ closure W, ContinuousAt u x) (hv : Continuous v)
    (hl : ∀ x ∈ W, UpperLeviAt b p c u x) (hg : ∀ x, UpperLeviAt b p d v x)
    (hpole : ∀ x ∈ frontier W, v x = ⊥ → u x = ⊥)
    (hmodels : ∀ y ∈ π ⁻¹' (frontier W ∩ {x | v x = ⊥}),
      ∃ (m : ℕ) (z : Fin m → Y → ℂ) (α β : Fin m → ℝ) (r s : ℝ) (g k : Y → ℝ),
      0 < r ∧ (∀ i, 0 < α i ∧ 0 < β i ∧ ContinuousAt (z i) y) ∧
      ContinuousAt g y ∧ ContinuousAt k y ∧
      ∀ᶠ t in 𝓝 y,
        u (π t) = poleLog r (∏ i, (‖z i t‖ ^ 2) ^ (α i)) + ↑(g t) ∧
        v (π t) = poleLog s (∏ i, (‖z i t‖ ^ 2) ^ (β i)) + ↑(k t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∃ (ρ : FunR) (ψ : X → WithBot ℝ),
        (∀ x, 0 < ρ x) ∧ Continuous ψ ∧ 0 < min c (τ^2*d) ∧
        (∀ x, UpperLeviAt b p (min c (τ^2*d)) ψ x) ∧
        (∀ x ∈ W, ψ x = max (u x) (scaledBranch τ (ρ x) (v x) + ↑C)) ∧
        (∀ x ∉ W, ψ =ᶠ[𝓝 x] fun y ↦ scaledBranch τ (ρ y) (v y) + ↑C) ∧
        (∀ x ∈ W, v x = ⊥ → u x ≠ ⊥ → ψ =ᶠ[𝓝 x] u) ∧
        ∀ x, ψ x = ⊥ ↔ v x = ⊥ ∧ (x ∈ W → u x = ⊥) := by
  have hk : IsCompact (frontier W ∩ {x | v x = ⊥}) :=
    (isClosed_frontier.inter (isClosed_eq hv continuous_const)).isCompact
  obtain ⟨Z,hZ,hkz,hcmp⟩ := compare_of_principalization (A := u) (B := v) hp hs hk
    (fun x hx ↦ hpole x hx.1 hx.2) hmodels
  exact exterior_of_comparison hb hn hc hd ho hu hv hl hg hZ hkz
    (hcmp.mono fun _ h x hx r hr ↦ (h x hx r hr).1)


/-- Point-dependent principalizations as in CT §3, p. 17. Their sources,
coordinate systems, and multiplicities may vary with the boundary point.
Only the product models at points of the indicated fiber are needed. -/
theorem exterior_of_local_products
    (hb : IsKahler b) (hn : IsNef n X (classOf n X p))
    (hc : 0 < c) (hd : 0 < d)
    {W : Set X} (ho : IsOpen W)
    (hu : ∀ x ∈ closure W, ContinuousAt u x) (hv : Continuous v)
    (hl : ∀ x ∈ W, UpperLeviAt b p c u x) (hg : ∀ x, UpperLeviAt b p d v x)
    (hpole : ∀ x ∈ frontier W, v x = ⊥ → u x = ⊥)
    (hmodel : ∀ x ∈ frontier W, v x = ⊥ →
      ∃ (U : Set X) (_ : IsOpen U) (_ : x ∈ U) (Y : Type*) (_t : TopologicalSpace Y)
        (π : Y → U), IsProperMap π ∧ Function.Surjective π ∧
        ∀ y, (π y : X) = x →
          ∃ (m : ℕ) (z : Fin m → Y → ℂ) (α β : Fin m → ℝ) (r s : ℝ) (g k : Y → ℝ),
          0 < r ∧ (∀ i, 0 < α i ∧ 0 < β i ∧ ContinuousAt (z i) y) ∧
          ContinuousAt g y ∧ ContinuousAt k y ∧
          ∀ᶠ t in 𝓝 y,
            u (π t) = poleLog r (∏ i, (‖z i t‖ ^ 2) ^ (α i)) + ↑(g t) ∧
            v (π t) = poleLog s (∏ i, (‖z i t‖ ^ 2) ^ (β i)) + ↑(k t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∃ (ρ : FunR) (ψ : X → WithBot ℝ),
        (∀ x, 0 < ρ x) ∧ Continuous ψ ∧ 0 < min c (τ^2*d) ∧
        (∀ x, UpperLeviAt b p (min c (τ^2*d)) ψ x) ∧
        (∀ x ∈ W, ψ x = max (u x) (scaledBranch τ (ρ x) (v x) + ↑C)) ∧
        (∀ x ∉ W, ψ =ᶠ[𝓝 x] fun y ↦ scaledBranch τ (ρ y) (v y) + ↑C) ∧
        (∀ x ∈ W, v x = ⊥ → u x ≠ ⊥ → ψ =ᶠ[𝓝 x] u) ∧
        ∀ x, ψ x = ⊥ ↔ v x = ⊥ ∧ (x ∈ W → u x = ⊥) := by
  let K := frontier W ∩ {x | v x = ⊥}
  have hk : IsCompact K :=
    (isClosed_frontier.inter (isClosed_eq hv continuous_const)).isCompact
  let S := {q : X × ℝ | ∀ r : ℝ, 0 ≤ r → u q.1 ≤ scaledBranch q.2 r (v q.1)}
  have hS : S ∈ 𝓝ˢ K ×ˢ 𝓝[>] (0 : ℝ) := by
    apply hk.mem_nhdsSet_prod_of_forall
    intro x hx
    obtain ⟨U,hU,hxU,Y,t,π,hp,hs,h⟩ := hmodel x hx.1 hx.2
    let a : U := ⟨x,hxU⟩
    obtain ⟨B,hoB,hB,hcmp⟩ := compare_of_principalization
      (A := u ∘ Subtype.val) (B := v ∘ Subtype.val) hp hs (K := {a}) isCompact_singleton
      (by rintro _ rfl;exact hpole x hx.1 hx.2)
      (fun y hy ↦ h y (congrArg Subtype.val (show π y = a from hy)))
    have hm : Subtype.val '' B ∈ 𝓝 x :=
      (hU.isOpenMap_subtype_val B hoB).mem_nhds ⟨a,hB (mem_singleton _),rfl⟩
    apply mem_prod_iff.mpr
    refine ⟨_,hm,_,hcmp,?_⟩
    rintro ⟨y,r⟩ ⟨⟨b',hb',rfl⟩,hr⟩
    exact fun s hs' ↦ (hr b' hb' s hs').1
  obtain ⟨Z,hZ,I,hI,hh⟩ := mem_prod_iff.mp hS
  apply exterior_of_comparison hb hn hc hd ho hu hv hl hg isOpen_interior
    (subset_interior_iff_mem_nhdsSet.mpr hZ)
  filter_upwards [hI] with r hr
  exact fun x hx ↦ hh (show (x,r) ∈ Z ×ˢ I from ⟨interior_subset hx,hr⟩)

end KAWA.CT
