module

public import MoveHolderPatch
public import LeanGeometry.KahlerRicciFlow.DomainRealization

/-!
# Coordinate translations for the actual potential domain

The global change of variables and its jet formula apply to every
variation on the atlas. A separate pullback of the Levi entries keeps the
full chart graph norm at a smaller exponent. The last statement concerns
a family of coefficient fields and makes no assertion of descent on overlaps.
-/

public section
namespace KAWA.LocalShift
open Set Filter
open scoped Topology ContDiff Manifold

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1800000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {α β : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => Icc (0 : ℝ) 1
local notation "D" => (potentialDomain s e K U α)
local notation "B" => (chartPieces s K β)

section Global

variable [T2Space X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- For each center the same cutoff works for every exponent, time and
variation. The global map has the desired center value and its inverse
realizes the transformed Levi matrix. -/
theorem exists_potential_translation
    (hc : ∀ y, ∃ i ∈ s, y ∈ (e i).val.source ∧ (e i).val y ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (i : ↥s) (hK : K i ⊆ (e i).val.target) {x : V} (hx : x ∈ interior (K i)) :
    ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧ tsupport χ ⊆ interior (K i) ∧
      (∀ᶠ z in 𝓝 x, χ z = 1) ∧
      ∀ᶠ a in 𝓝 (0 : V), ∃ G : X ≃ₜ X,
        G ((e i).val.symm x) = (e i).val.symm (x + a) ∧
        (∀ y ∉ (e i).val.symm '' tsupport χ, (G : X → X) =ᶠ[𝓝 y] id ∧
          (G.symm : X → X) =ᶠ[𝓝 y] id) ∧
        ∀ z ∈ (e i).val.target, shift χ a z ∈ (e i).val.target ∧
          G ((e i).val.symm z) = (e i).val.symm (shift χ a z) ∧
          ∀ α : ℝ, ∀ u : ↥(potentialDomain s e K U α), ∀ t ∈ J,
            let f := fun y ↦ potentialValue u (y,t)
            let w := f ∘ (e i).val.symm
            ContDiffAt ℝ 2 (f ∘ G.symm ∘ (e i).val.symm) (shift χ a z) ∧
              chartLevi (f ∘ G.symm) (e i) (shift χ a z) =
                leviMatrix (recover χ a z (fderiv ℝ w z, fderiv ℝ (fderiv ℝ w) z)).2 := by
  obtain ⟨χ,hχ,hs,hb,hU,hx'⟩ := exists_shift_cutoff hx
  refine ⟨χ,hχ,hs,hb,hU,hx',?_⟩
  have h := eventually_global_translation (e i).val hχ hs hb
    (hU.trans (interior_subset.trans hK))
  filter_upwards [h] with a ha
  obtain ⟨G,hG,hz⟩ := ha
  refine ⟨G,?_,hG,?_⟩
  · simpa only [shift,hx'.self_of_nhds,one_smul] using
      (hz x (hK (interior_subset hx))).2.1
  intro z hzt
  refine ⟨(hz z hzt).1,(hz z hzt).2.1,?_⟩
  intro α u t ht f w
  have hu := potentialValue_contDiffAt hc ho hk u t ht (e i) z hzt
  have hh := (hz z hzt).2.2 f hu
  exact ⟨hh.1,congrArg leviMatrix (congrArg Prod.snd hh.2.symm)⟩

end Global

/-- Pull back the original Levi entries as scalar coefficient functions
before computing any Jacobian corrections. All matrix entries and all
times are covered by a single neighborhood in the shift variable. -/
theorem exists_moved_potential_entries
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (i : ↥s) {χ : V → ℝ} (hc : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) (hb : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hK : tsupport χ ⊆ K i) (u : ↥D) (hβ : 0 < β) (ha : β < α) :
    ∃ b : V → Fin n → Fin n → ↥B × ↥B, ContinuousAt b 0 ∧
      ∀ᶠ a in 𝓝 (0 : V), ∀ k l : Fin n, ∀ p : J ×ˢ K i,
        let M := chartLevi (fun y ↦ potentialValue u (y,p.val.1)) (e i) (shift χ a p.val.2)
        ((b a k l).1.val.1 ⟨i,p⟩ = (M k l).re ∧ (b a k l).2.val.1 ⟨i,p⟩ = (M k l).im) := by
  have hw (k l : Fin n) :
      ∃ b : V → ↥B × ↥B, ContinuousAt b 0 ∧
        ∀ᶠ a in 𝓝 (0 : V), ∀ p : J ×ˢ K i,
          let M := chartLevi (fun y ↦ potentialValue u (y,p.val.1)) (e i) (shift χ a p.val.2)
          ((b a).1.val.1 ⟨i,p⟩ = (M k l).re ∧ (b a).2.val.1 ⟨i,p⟩ = (M k l).im) := by
    let v := u.val.2.2.2.2 k l
    obtain ⟨r,hr,hr'⟩ := exists_chartPieces_shift v.1 hβ ha i hc hs hb hK
    obtain ⟨m,hm,hm'⟩ := exists_chartPieces_shift v.2 hβ ha i hc hs hb hK
    refine ⟨fun a ↦ (r a,m a),hr.prodMk_nhds hm,?_⟩
    filter_upwards [hr',hm'] with a h h'
    intro p M
    obtain ⟨hz,he⟩ := h.1 p
    obtain ⟨_,he'⟩ := h'.1 p
    let q : ChartPoints s K := ⟨i,⟨(p.val.1,shift χ a p.val.2),p.property.1,hz⟩⟩
    have hv := potentialEntry_spec ho hk q u k l
    exact ⟨he.trans hv.1,he'.trans hv.2⟩
  choose b h using hw
  refine ⟨fun a k l ↦ b k l a,?_,?_⟩
  · exact tendsto_pi_nhds.mpr fun k ↦ tendsto_pi_nhds.mpr fun l ↦ (h k l).1
  · exact eventually_all.mpr fun k ↦ eventually_all.mpr fun l ↦ (h k l).2

end KAWA.LocalShift
