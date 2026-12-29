module

public import SectionLocalCurvature
public import LeanGeometry.KahlerRicciFlow.LocalMetric
import all SectionLocalBounds

/-! # The two descriptions of the singularity set in KAWA Proposition 4.7 -/

public section
noncomputable section
namespace KAWA
open Complex Matrix Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder Topology ENNReal

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1400000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ


variable {w : ℝ → ↥(closedForms n X)} {T : ℝ}
open TopologicalSpace

/-- The estimates used in Proposition 4.7. The scalar upper bound on the open set gives
the potential, speed and metric bounds there. A second constant controls each spatial
derivative of the metric on a compact part of the chart. All constants are independent
of the solution. -/
theorem local_bounds_of_scalar_upper (hb : IsKahler b) (hT : 0 < T)
    (Ω : PositiveVolume n X) (A : ℝ) (U : Opens X) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    (∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow b w T),
      (∀ x ∈ U, ∀ s (hs : s ∈ Ico 0 T), scalarCurvature (w s) (hw.2.2.choose s hs) x ≤ A) →
      ∀ t ∈ Ico 0 T, (∀ x ∈ U, |flowPotential hw.1 hw.2.2.choose Ω t x| +
        |derivWithin (fun r ↦ flowPotential hw.1 hw.2.2.choose Ω r x) (Ico 0 T) t| ≤ C) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U → ∀ v : V,
        D⁻¹ * b.val e z ![v,I • v] ≤ (w t).val e z ![v,I • v] ∧
        (w t).val e z ![v,I • v] ≤ D * b.val e z ![v,I • v]) ∧
    ∀ (e : Chart n X) (j : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      (∀ z ∈ K, e.val.symm z ∈ U) → ∃ B : ℝ, 0 < B ∧
      ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow b w T),
      (∀ x ∈ U, ∀ s (hs : s ∈ Ico 0 T), scalarCurvature (w s) (hw.2.2.choose s hs) x ≤ A) →
      ∀ t ∈ Ico 0 T, ∀ z ∈ K, ‖iteratedFDeriv ℝ j (metricMatrix (w t) e) z‖ ≤ B := by
  obtain ⟨C,hC,hp⟩ := local_potential_speed_of_scalar_upper hb Ω hT A
  obtain ⟨D,hD,hd⟩ := local_metric_of_scalar_upper hb hT A
  refine ⟨C,D,hC,hD,?_,?_⟩
  · intro v hv hs t ht
    exact ⟨hp v hv _ hs t ht,hd v hv _ hs t ht⟩
  intro e j K hk hs hu
  obtain ⟨B,hB⟩ := local_coordinate_metric_bound hb hT hD U.isOpen e hk hs hu j
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro v hv ha t ht z hz
  exact (hB v hv (hd v hv _ ha) t ht z hz).trans (le_max_right _ _)

/-- A one-sided scalar bound gives a smooth limit on the entire indicated open set,
with compact-open convergence in each derivative. -/
theorem smoothTerminalOn_of_scalar_upper (hb : IsKahler b) (hw : IsKahlerRicciFlow b w T)
    (hT : 0 < T) (U : Opens X) [Nonempty U] {A : ℝ}
    (hs : ∀ t (ht : t ∈ Ico 0 T), ∀ y ∈ U, scalarCurvature (w t) (hw.2.2.choose t ht) y ≤ A) :
    ∃ a : ↥(closedForms n U), OpenDomain.IsKahler a ∧ SmoothTerminalOn U w T a := by
  obtain ⟨D,hD,hd⟩ := local_metric_of_scalar_upper hb hT A
  apply local_metric_limit hb hw hT U
  intro K _ hk
  exact ⟨D,hD,hd w hw K (fun x hx t ht ↦ hs t ht x (hk hx))⟩

/-- KAWA Proposition 4.7, pp. 29–30. Both identities concern the geometric
singularity set of the given flow. The neighborhoods and bounds in the first
identity are uniform up to the finite terminal time. -/
theorem singularitySet_characterizations (hb : IsKahler b) (hw : IsKahlerRicciFlow b w T)
    (hT : 0 < T) :
    singularitySet w T = univ \ {x : X | ∃ U : Set X, x ∈ U ∧ IsOpen U ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t (ht : t ∈ Ico 0 T), ∀ y ∈ U,
        scalarCurvature (w t) (hw.2.2.choose t ht) y ≤ C} ∧
    singularitySet w T = univ \ {x : X | ∃ (U : Opens X) (hx : x ∈ U),
      letI : Nonempty U := ⟨⟨x,hx⟩⟩
      ∃ a : ↥(closedForms n U), OpenDomain.IsKahler a ∧ SmoothTerminalOn U w T a} := by
  let S := {x : X | ∃ U : Set X, x ∈ U ∧ IsOpen U ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t (ht : t ∈ Ico 0 T), ∀ y ∈ U,
        scalarCurvature (w t) (hw.2.2.choose t ht) y ≤ C}
  let R := {x : X | ∃ (U : Opens X) (hx : x ∈ U),
      letI : Nonempty U := ⟨⟨x,hx⟩⟩
      ∃ a : ↥(closedForms n U), OpenDomain.IsKahler a ∧ SmoothTerminalOn U w T a}
  have hs : (singularitySet w T)ᶜ ⊆ S := by
    intro x hx
    obtain ⟨U,hx',ho,C,hC,h⟩ := scalar_bound_of_notMem_singularitySet hw hx
    exact ⟨U,hx',ho,C,hC,fun t ht y hy ↦ (le_abs_self _).trans (h t ht y hy)⟩
  have hr : S ⊆ R := by
    rintro x ⟨U,hx,ho,C,_,h⟩
    let W : Opens X := ⟨U,ho⟩
    let : Nonempty W := ⟨⟨x,hx⟩⟩
    exact ⟨W,hx,smoothTerminalOn_of_scalar_upper hb hw hT W h⟩
  have ht : R ⊆ (singularitySet w T)ᶜ := by
    rintro x ⟨U,hx,a,ha,h⟩
    let : Nonempty U := ⟨⟨x,hx⟩⟩
    exact notMem_singularitySet_of_smoothTerminalOn hw hT ha h hx
  have h₁ : S = (singularitySet w T)ᶜ := Subset.antisymm (hr.trans ht) hs
  have h₂ : R = (singularitySet w T)ᶜ := Subset.antisymm ht (hs.trans hr)
  change singularitySet w T = univ \ S ∧ singularitySet w T = univ \ R
  simp [h₁,h₂]

end KAWA
