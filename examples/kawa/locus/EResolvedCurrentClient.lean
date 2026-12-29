module

import EResolvedCurrent
import Mathlib.Util.AssertNoSorry

/-! # From positive intersection to a common potential on the resolution -/

noncomputable section
namespace KAWA.CT
open Set KAWA.Yau KAWA.Mass
open scoped ContDiff Manifold
set_option maxHeartbeats 1900000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {m n : ℕ} {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) Y] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  [T2Space Y] [CompactSpace Y] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)} {b : ↥(closedForms m Y)}
local notation "P" => (Fin m → ℂ)
local notation "Q" => (Fin n → ℂ)
local notation "F" => C^ω⟮𝓘(ℂ,P), Y; 𝓘(ℂ,Q), X⟯


example [PreconnectedSpace Y] [NeZero m]
    (hp : IsKahler p) (hb : IsKahler b) {V : Set X} {D : Set Y} {r : X → Y}
    {f : F} (h : OverRegular V f D r) (ha : IsNef n X (classOf n X α))
    (hi : IsIrreducibleAnalyticSubvariety Q V) (ho : (regularPart (n := n) m V).Nonempty)
    {x : X} (hx : x ∈ V) (hout : x ∉ integralNull α) :
    let M := mixedPowerIntegral hb (holomorphicPull f α) (Finset.univ.erase (0 : Fin m))
    let t := regularIntegral m V α / ((m : ℝ) * M)
    0 < regularIntegral m V α ∧ 0 < M ∧ 0 < t ∧ HasGlobalPotential hb (holomorphicPull f α) t :=
  strict_on_resolution hp hb h ha hi ho hx hout

example [PreconnectedSpace Y] [NeZero m]
    (hp : IsKahler p) (hb : IsKahler b) {V : Set X} {D : Set Y} {r : X → Y}
    {f : F} (h : OverRegular V f D r) (ha : IsNef n X (classOf n X α))
    (hi : IsIrreducibleAnalyticSubvariety Q V) (ho : (regularPart (n := n) m V).Nonempty)
    (hv : ¬ V ⊆ integralNull α) :
    ∃ t : ℝ, 0 < t ∧ ∃ ψ : Y → WithBot ℝ, UpperSemicontinuous ψ ∧
      RepresentsCurrent hb (holomorphicPull f α) t ψ := by
  obtain ⟨x,hx,hout⟩ := Set.not_subset.mp hv
  obtain ⟨_,_,ht,ψ,H⟩ := strict_on_resolution hp hb h ha hi ho hx hout
  refine ⟨_,ht,ψ,?_,H⟩
  obtain ⟨_,_,hu,_⟩ := H
  exact hu

assert_no_sorry KAWA.CT.strict_on_resolution
#print axioms KAWA.CT.strict_on_resolution

end KAWA.CT
