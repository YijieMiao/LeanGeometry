module

import SectionLocalRegular
import Mathlib.Util.AssertNoSorry

/-! # Public applications of the two identities and the estimates in Proposition 4.7 -/

noncomputable section
namespace KAWA
open Set Complex Filter TopologicalSpace
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 700000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "V" => (Fin n → ℂ)

assert_no_sorry log_coordinate_bound_on_open
#print axioms log_coordinate_bound_on_open
assert_no_sorry SmoothTerminalOn
#print axioms SmoothTerminalOn
assert_no_sorry local_metric_limit
#print axioms local_metric_limit
assert_no_sorry notMem_singularitySet_of_smoothTerminalOn
#print axioms notMem_singularitySet_of_smoothTerminalOn
assert_no_sorry local_bounds_of_scalar_upper
#print axioms local_bounds_of_scalar_upper
assert_no_sorry smoothTerminalOn_of_scalar_upper
#print axioms smoothTerminalOn_of_scalar_upper
assert_no_sorry singularitySet_characterizations
#print axioms singularitySet_characterizations

example (hb : IsKahler b) (hw : IsKahlerRicciFlow b w T) (hT : 0 < T) :
    singularitySet w T = univ \ {x : X | ∃ W : Set X, x ∈ W ∧ IsOpen W ∧ ∃ C : ℝ,
      0 < C ∧ ∀ t (ht : t ∈ Ico 0 T), ∀ y ∈ W, scalarCurvature (w t) (hw.2.2.choose t ht) y ≤ C} ∧
    singularitySet w T = univ \ {x : X | ∃ (W : Opens X) (h : x ∈ W),
      letI : Nonempty W := ⟨⟨x,h⟩⟩
      ∃ g : ↥(closedForms n W), OpenDomain.IsKahler g ∧
        ∀ (e : Chart n W) (j : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
        TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ j ((OpenDomain.restrictForm W (w t)).val e))
          (iteratedFDeriv ℝ j (g.val e)) (𝓝[<] T) K} :=
  singularitySet_characterizations hb hw hT

example (hb : IsKahler b) (hT : 0 < T) (Ω : PositiveVolume n X) (A : ℝ) (U : Opens X) :
    ∃ M N : ℝ, 0 < M ∧ 0 < N ∧
    (∀ (v : ℝ → ↥(closedForms n X)) (hv : IsKahlerRicciFlow b v T),
      (∀ x ∈ U, ∀ t (ht : t ∈ Ico 0 T), scalarCurvature (v t) (hv.2.2.choose t ht) x ≤ A) →
      ∀ t ∈ Ico 0 T, (∀ x ∈ U,
        |flowPotential hv.1 hv.2.2.choose Ω t x| +
        |derivWithin (fun s ↦ flowPotential hv.1 hv.2.2.choose Ω s x) (Ico 0 T) t| ≤ M) ∧
      ∀ (i : Chart n X) y, y ∈ i.val.target → i.val.symm y ∈ U → ∀ ξ : V,
        N⁻¹ * b.val i y ![ξ,I • ξ] ≤ (v t).val i y ![ξ,I • ξ] ∧
        (v t).val i y ![ξ,I • ξ] ≤ N * b.val i y ![ξ,I • ξ]) ∧
    ∀ (i : Chart n X) (j : ℕ) (K : Set V), IsCompact K → K ⊆ i.val.target →
      (∀ y ∈ K, i.val.symm y ∈ U) → ∃ D : ℝ, 0 < D ∧
      ∀ (v : ℝ → ↥(closedForms n X)) (hv : IsKahlerRicciFlow b v T),
      (∀ x ∈ U, ∀ t (ht : t ∈ Ico 0 T), scalarCurvature (v t) (hv.2.2.choose t ht) x ≤ A) →
      ∀ t ∈ Ico 0 T, ∀ y ∈ K, ‖iteratedFDeriv ℝ j (metricMatrix (v t) i) y‖ ≤ D :=
  local_bounds_of_scalar_upper hb hT Ω A U

variable (hb : IsKahler b) (hw : IsKahlerRicciFlow b w T) (hT : 0 < T)
    (U : Opens X) [Nonempty U]


include hb hw hT in
example (M : ℝ)
    (hs : ∀ s (h : s ∈ Ico 0 T), ∀ x ∈ U, scalarCurvature (w s) (hw.2.2.choose s h) x ≤ M) :
    ∃ g : ↥(closedForms n U), OpenDomain.IsKahler g ∧ SmoothTerminalOn U w T g :=
  smoothTerminalOn_of_scalar_upper hb hw hT U hs

include hb hw hT in
example (hc : ∀ K : Set X, IsCompact K → K ⊆ U → ∃ A : ℝ, 0 < A ∧
      ∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ K → ∀ v : V,
        A⁻¹ * b.val e z ![v,I • v] ≤ (w t).val e z ![v,I • v] ∧
        (w t).val e z ![v,I • v] ≤ A * b.val e z ![v,I • v]) : ∃ g : ↥(closedForms n U), OpenDomain.IsKahler g ∧ SmoothTerminalOn U w T g :=
  local_metric_limit hb hw hT U hc

include hb hw hT in
example (hc : ∀ K : Set X, IsCompact K → K ⊆ U → ∃ A : ℝ, 0 < A ∧
      ∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ K → ∀ v : V,
        A⁻¹ * b.val e z ![v,I • v] ≤ (w t).val e z ![v,I • v] ∧
        (w t).val e z ![v,I • v] ≤ A * b.val e z ![v,I • v]) (Ω : PositiveVolume n X) (e : Chart n X) {K : Set V} (hk : IsCompact K)
    (hs : K ⊆ e.val.target) (hu : ∀ y ∈ K, e.val.symm y ∈ U) (j : ℕ) :
    ∃ D : ℝ, ∀ t ∈ Ico 0 T, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ j (kahlerLog (w t) Ω ∘ e.val.symm) y‖ ≤ D :=
  log_coordinate_bound_on_open hb hw hT U hc Ω e hk hs hu j

include hw hT in
example (g : ↥(closedForms n U)) (hg : OpenDomain.IsKahler g) (hs : SmoothTerminalOn U w T g)
    (x : X) (hx : x ∈ U) : x ∉ singularitySet w T :=
  notMem_singularitySet_of_smoothTerminalOn hw hT hg hs hx

end KAWA
