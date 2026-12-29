module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry
import LeanGeometry.KahlerRicciFlow.CalabiBackgroundBound

/-! # Pointwise elliptic Calabi formulas and a compact subchart estimate -/

noncomputable section
namespace KAWA.Elliptic
open Matrix Complex Set
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder Matrix.Norms.Elementwise
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1700000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b g : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => (Fin n → ℂ)

example (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target)
    {P : Mat} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) :
    let Q := (metricMatrix g e z)⁻¹
    let R := metricMatrix (ricciForm g hg) e
    connectionFrameLaplacian b g e z P =
      backgroundContraction b g e z -
        (fun k ↦ Q * (wirtinger R z (Pi.single k 1) - R z * chernSymbol g e z k)) :=
  connectionFrameLaplacian_static hb hg e hz hP

example (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target)
    {P : Mat} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) :
    let G := metricMatrix g e z
    let Q := G⁻¹
    let R := metricMatrix (ricciForm g hg) e
    let q := Q * R z * Q
    let D := fun k ↦ chernSymbol g e z k - chernSymbol b e z k
    let d := fun k ↦ Q * (R z * chernSymbol g e z k - wirtinger R z (Pi.single k 1))
    let B := backgroundContraction b g e z
    (calabiContraction q Q G D D + calabiContraction Q q G D D +
      calabiContraction Q Q (-R z) D D + calabiContraction Q Q G d D +
      calabiContraction Q Q G D d).re -
      complexLaplacian hg (calabiFunction hb hg) (e.val.symm z) =
      (calabiContraction Q Q G (-B) D + calabiContraction Q Q G D (-B)).re -
        calabiDissipation b g e z P :=
  complexLaplacian_calabi_static hb hg e hz hP

example (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) :
    let G := metricMatrix g e z
    let Q := G⁻¹
    let R := metricMatrix (ricciForm g hg) e
    let q := Q * R z * Q
    let D := fun k ↦ chernSymbol g e z k - chernSymbol b e z k
    let d := fun k ↦ Q * (R z * chernSymbol g e z k - wirtinger R z (Pi.single k 1))
    let S := calabiFunction hb hg (e.val.symm z)
    (calabiContraction q Q G D D + calabiContraction Q q G D D +
      calabiContraction Q Q (-R z) D D + calabiContraction Q Q G d D +
      calabiContraction Q Q G D d).re - S - connectionSquare G (backgroundContraction b g e z) ≤
        complexLaplacian hg (calabiFunction hb hg) (e.val.symm z) :=
  complexLaplacian_calabi_lower hb hg e hz

-- The background constant is fixed before the metric and evaluation point.
example (hb : IsKahler b) (e : Chart n X) {K : Set V} (hK : IsCompact K)
    (hs : K ⊆ e.val.target) {N : ℝ} (hN : 0 < N) :
    ∃ A : ℝ, 0 < A ∧ ∀ (g : ↥(closedForms n X)) (hg : IsKahler g), ∀ z ∈ K,
      (∀ v : V, N⁻¹ * b.val e z ![v,I • v] ≤ g.val e z ![v,I • v] ∧
          g.val e z ![v,I • v] ≤ N * b.val e z ![v,I • v]) →
      let G := metricMatrix g e z
      let Q := G⁻¹
      let R := metricMatrix (ricciForm g hg) e
      let q := Q * R z * Q
      let D := fun k ↦ chernSymbol g e z k - chernSymbol b e z k
      let d := fun k ↦ Q * (R z * chernSymbol g e z k - wirtinger R z (Pi.single k 1))
      let S := calabiFunction hb hg (e.val.symm z)
      (calabiContraction q Q G D D + calabiContraction Q q G D D +
        calabiContraction Q Q (-R z) D D + calabiContraction Q Q G d D +
        calabiContraction Q Q G D d).re - S - A * (1 + S) ≤
          complexLaplacian hg (calabiFunction hb hg) (e.val.symm z) := by
  obtain ⟨A,hA,H⟩ := exists_background_contraction_bound hb e hK hs hN
  refine ⟨A,hA,fun g hg z hz h ↦ ?_⟩
  have hB := H g hg z hz h
  rw [← calabiFunction_apply hb hg e (hs hz)] at hB
  exact (sub_le_sub_left hB _).trans (complexLaplacian_calabi_lower hb hg e (hs hz))

assert_no_sorry KAWA.Elliptic.connectionFrameLaplacian_static
assert_no_sorry KAWA.Elliptic.complexLaplacian_calabi_static
assert_no_sorry KAWA.Elliptic.complexLaplacian_calabi_lower
#print axioms KAWA.Elliptic.connectionFrameLaplacian_static
#print axioms KAWA.Elliptic.complexLaplacian_calabi_static
#print axioms KAWA.Elliptic.complexLaplacian_calabi_lower

end KAWA.Elliptic
