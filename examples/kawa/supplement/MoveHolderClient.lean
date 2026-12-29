module

public import MoveHolderCusp
public import MoveHolderPotential
import Mathlib.Util.AssertNoSorry

/-!
# Clients for spatial pullback and interpolation

Check the pair of weighted components, the exact center translation and
the original-coordinate jet identity used by scalar comparison.
-/

public section
namespace KAWA.MoveHolderClient
open LeanGeometry KAWA.LocalShift Set Filter
open scoped Topology ContDiff Manifold NNReal

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1800000

section Graph

variable {P Q A : Type*} [TopologicalSpace A] {x : A}
  {a b : Q → P} {d : Q → ℝ} {α β C δ : ℝ}

example (hd : ∀ q, 0 ≤ d q) (hb : 0 < β) (ha : β < α)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (u : ↥(holderGraph a b (fun q ↦ d q ^ β)))
    (hv : ∀ p, ‖u.val.1 p‖ ≤ C * δ ^ α)
    (hi : ∀ q, ‖u.val.1 (a q) - u.val.1 (b q)‖ ≤ 2 * C * d q ^ α) :
    ‖u‖ ≤ max (C * δ ^ α) (2 * C * δ ^ (α - β)) :=
  holderGraph.norm_le_rpow_of_increment hd hb ha hC hδ u hv hi

example (hd : ∀ q, 0 ≤ d q) (hb : 0 < β) (ha : β < α) (hC : 0 ≤ C)
    {r : A → ℝ} (hr : Tendsto r (𝓝 x) (𝓝 0)) (f : A → P → ℝ)
    (hf : ∀ᶠ t in 𝓝 x, (∀ p, ‖f t p‖ ≤ C) ∧
      (∀ q, ‖f t (a q) - f t (b q)‖ ≤ C * d q ^ α) ∧
      0 ≤ r t ∧ ∀ p, ‖f t p - f x p‖ ≤ C * r t ^ α) :
    ∃ u : A → ↥(holderGraph a b (fun q ↦ d q ^ β)), ContinuousAt u x ∧
      ∀ᶠ t in 𝓝 x, ∀ p, (u t).val.1 p = f t p :=
  holderGraph.exists_continuousAt_rpow hd hb ha hC hr f hf

end Graph

section Space

variable {X E : Type*} [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

example {K : Set E} {x : E} (hx : x ∈ interior K) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧ tsupport χ ⊆ interior K ∧
      ∀ᶠ z in 𝓝 x, χ z = 1 :=
  exists_shift_cutoff hx

example {χ : E → ℝ} (hc : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (hb : ∀ z, χ z ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ a in 𝓝 (0 : E), ∃ g : E ≃ₜ E, (∀ z, g z = z + χ z • a) ∧
      ContDiff ℝ ∞ (g : E → E) ∧ ContDiff ℝ ∞ (g.symm : E → E) ∧
      LipschitzWith 2 g ∧ (∀ z, dist (g z) z ≤ ‖a‖) ∧
      (∀ U : Set E, tsupport χ ⊆ U → BijOn g U U) ∧
      ∀ z, let l := fderiv ℝ χ z
           1 / 2 ≤ 1 + l a ∧ ∃ B : E ≃L[ℝ] E,
             HasFDerivAt (g : E → E) (B : E →L[ℝ] E) z ∧
             (∀ v, B.symm v = v - (l v / (1 + l a)) • a) ∧
             ‖(B.symm : E →L[ℝ] E)‖ ≤ 2 :=
  eventually_local_translation hc hk hb

example (e : OpenPartialHomeomorph X E) {χ : E → ℝ}
    (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (hb : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hs : tsupport χ ⊆ e.target) :
    ∀ᶠ a in 𝓝 (0 : E), ∃ G : X ≃ₜ X,
      (∀ x ∉ e.symm '' tsupport χ, (G : X → X) =ᶠ[𝓝 x] id ∧
        (G.symm : X → X) =ᶠ[𝓝 x] id) ∧
      ∀ z ∈ e.target, shift χ a z ∈ e.target ∧ G (e.symm z) = e.symm (shift χ a z) ∧
        ∀ f : X → ℝ, ContDiffAt ℝ 2 (f ∘ e.symm) z →
          let u := f ∘ G.symm ∘ e.symm
          ContDiffAt ℝ 2 u (shift χ a z) ∧
            recover χ a z (fderiv ℝ (f ∘ e.symm) z, fderiv ℝ (fderiv ℝ (f ∘ e.symm)) z) =
              (fderiv ℝ u (shift χ a z),fderiv ℝ (fderiv ℝ u) (shift χ a z)) :=
  eventually_global_translation e hc hk hb hs

end Space

variable {n : ℕ} {X : Type*} {s : Finset X} {K D : X → Set (Fin n → ℂ)}
  {α β : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => Icc (0 : ℝ) 1

example {A : Type*} [TopologicalSpace A] [Zero A] {r : A → ℝ}
    {φ : A → X → V → V} (u : ↥(chartPieces s K α))
    (hβ : 0 < β) (ha : β < α) (L : ℝ≥0) (hr : Tendsto r (𝓝 0) (𝓝 0))
    (h0 : ∀ i ∈ s, ∀ z ∈ D i, φ 0 i z = z)
    (hφ : ∀ᶠ a in 𝓝 0, ∀ i ∈ s, MapsTo (φ a i) (D i) (K i) ∧
      LipschitzOnWith L (φ a i) (D i) ∧ ∀ z ∈ D i, dist (φ a i z) z ≤ r a) :
    ∃ b : A → ↥(chartPieces s D β), ContinuousAt b 0 ∧
      ∀ᶠ a in 𝓝 0, ∀ p : ChartPoints s D, ∃ h : φ a p.1 p.2.val.2 ∈ K p.1,
        (b a).val.1 p =
          u.val.1 ⟨p.1,⟨(p.2.val.1,φ a p.1 p.2.val.2),p.2.property.1,h⟩⟩ :=
  exists_chartPieces_move u hβ ha L hr h0 hφ

example (u : ↥(chartPieces s K α)) (hβ : 0 < β) (ha : β < α)
    (i : ↥s) {χ : V → ℝ} (hc : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (hb : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hs : tsupport χ ⊆ K i) :
    ∃ b : V → ↥(chartPieces s K β), ContinuousAt b 0 ∧
      ∀ᶠ a in 𝓝 (0 : V), (∀ p : J ×ˢ K i, ∃ h : p.val.2 + χ p.val.2 • a ∈ K i,
        (b a).val.1 ⟨i,p⟩ =
          u.val.1 ⟨i,⟨(p.val.1,p.val.2 + χ p.val.2 • a),p.property.1,h⟩⟩) ∧
        ∀ j : ↥s, j ≠ i → ∀ p : J ×ˢ K j, (b a).val.1 ⟨j,p⟩ = u.val.1 ⟨j,p⟩ :=
  exists_chartPieces_shift u hβ ha i hc hk hb hs

example [NeZero n] (hα : 0 < α) (hl : α < 1) :
    let K' := fun _ : Unit ↦ Metric.closedBall (0 : V) 1
    let s' := ({()} : Finset Unit)
    ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧ tsupport χ ⊆ interior (Metric.closedBall (0 : V) 1) ∧
      (∀ᶠ z in 𝓝 0, χ z = 1) ∧
      ∃ b : V → ↥(chartPieces s' K' α),
        (∀ᶠ a in 𝓝 0, ∀ p : ChartPoints s' K',
          (b a).val.1 p = ‖p.2.val.2 + χ p.2.val.2 • a‖ ^ α) ∧
        (∀ᶠ a in 𝓝[≠] 0, 2 ≤ ‖b a - b 0‖) ∧ ¬ ContinuousAt b 0 :=
  spatial_shift_counterexample (n := n) hα hl

variable [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {e : X → Chart n X} {U : X → Set (Fin n → ℂ)}
local notation "B" => (chartPieces s K β)

example (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (i : ↥s) {χ : V → ℝ} (hc : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) (hb : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hK : tsupport χ ⊆ K i) (u : ↥(potentialDomain s e K U α)) (hβ : 0 < β) (ha : β < α) :
    ∃ b : V → Fin n → Fin n → ↥B × ↥B, ContinuousAt b 0 ∧
      ∀ᶠ a in 𝓝 (0 : V), ∀ k l : Fin n, ∀ p : J ×ˢ K i,
        let M := chartLevi (fun y ↦ potentialValue u (y,p.val.1)) (e i) (shift χ a p.val.2)
        ((b a k l).1.val.1 ⟨i,p⟩ = (M k l).re ∧ (b a k l).2.val.1 ⟨i,p⟩ = (M k l).im) :=
  exists_moved_potential_entries ho hk i hc hs hb hK u hβ ha

variable [T2Space X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example (hc : ∀ y, ∃ i ∈ s, y ∈ (e i).val.source ∧ (e i).val y ∈ interior (K i))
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
                leviMatrix (recover χ a z (fderiv ℝ w z, fderiv ℝ (fderiv ℝ w) z)).2 :=
  exists_potential_translation hc ho hk i hK hx

end KAWA.MoveHolderClient

assert_no_sorry LeanGeometry.holderGraph.norm_le_rpow_of_increment
#print axioms LeanGeometry.holderGraph.norm_le_rpow_of_increment
assert_no_sorry LeanGeometry.holderGraph.exists_continuousAt_rpow
#print axioms LeanGeometry.holderGraph.exists_continuousAt_rpow
assert_no_sorry KAWA.exists_chartPieces_move
#print axioms KAWA.exists_chartPieces_move
assert_no_sorry KAWA.exists_shift_cutoff
#print axioms KAWA.exists_shift_cutoff
assert_no_sorry KAWA.eventually_local_translation
#print axioms KAWA.eventually_local_translation
assert_no_sorry KAWA.exists_chartPieces_shift
#print axioms KAWA.exists_chartPieces_shift
assert_no_sorry KAWA.spatial_shift_counterexample
#print axioms KAWA.spatial_shift_counterexample
assert_no_sorry KAWA.LocalShift.eventually_global_translation
#print axioms KAWA.LocalShift.eventually_global_translation
assert_no_sorry KAWA.LocalShift.exists_potential_translation
#print axioms KAWA.LocalShift.exists_potential_translation
assert_no_sorry KAWA.LocalShift.exists_moved_potential_entries
#print axioms KAWA.LocalShift.exists_moved_potential_entries
