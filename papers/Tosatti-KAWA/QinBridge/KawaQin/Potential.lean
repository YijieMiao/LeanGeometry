module

public import KawaQin.Scalar
public import LeanWorkspace.KAWA.ComponentPotential
public import LeanWorkspace.KAWA.Pluriharmonic
import DifferentialGeometry.Analysis.Elliptic.Poisson

/-! # KAWA Lemma 2.1 on a compact Kähler manifold -/

public section
namespace KAWA
open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff
attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w a : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Zero dimension is handled separately before invoking elliptic theory. -/
theorem connected_exact_potential [ConnectedSpace X] (hw : IsKahler w) (ha : IsExactForm a) :
    ∃ u : FunR, ddC n X u = a := by
  by_cases hn : n = 0
  · exact ⟨0, (map_zero _).trans (exact_zero_dimensional hw ha hn).symm⟩
  let : NeZero n := ⟨hn⟩
  let := realEuclideanModel_finrank_ne_zero n
  obtain ⟨u, ⟨-, hu⟩, -⟩ :=
    DifferentialGeometry.Analysis.Elliptic.Poisson.existsUnique_meanZero_smooth_poisson
      (I := J) (M := X) (realMetric hw) (smoothRealModelEquiv ((2 : ℝ) • metricTrace hw a))
      (integral_twice_trace_eq_zero hw ha)
  exact ⟨_, (real_poisson_iff_potential hw ha u).mp hu⟩

/-- Existence holds without connectedness, even on the empty manifold. -/
theorem exists_exact_potential (hw : IsKahler w) (ha : IsExactForm a) :
    ∃ u : FunR, ddC n X u = a := by
  refine exists_ddC_of_connected ?_ hw ha
  intro Y _ _ _ _ _ _ w' a' hw' ha'
  exact connected_exact_potential hw' ha'

/-- Lemma 2.1 with the appropriate uniqueness conclusion for arbitrary X. -/
theorem ddbar_lemma_on_components (hw : IsKahler w) (ha : IsExactForm a) :
    ∃ u : FunR, ddC n X u = a ∧ ∀ v : FunR, ddC n X v = a →
      ∀ x : X, ∃ c : ℝ, ∀ y ∈ connectedComponent x, v y = u y + c := by
  obtain ⟨u, hu⟩ := exists_exact_potential hw ha
  exact ⟨u, hu, fun v hv ↦ potential_unique_on_component v u (hv.trans hu.symm)⟩

/-- KAWA Lemma 2.1 under the connectedness convention. -/
theorem ddbar_lemma [PreconnectedSpace X] (hw : IsKahler w) (ha : IsExactForm a) :
    ∃ u : FunR, ddC n X u = a ∧ ∀ v : FunR, ddC n X v = a →
      ∃ c : ℝ, ∀ x, v x = u x + c := by
  obtain ⟨u, hu⟩ := exists_exact_potential hw ha
  exact ⟨u, hu, fun v hv ↦ potential_unique v u (hv.trans hu.symm)⟩

/-- Even for a fixed exact form the single-constant formulation characterizes
preconnectedness. Subtracting two potentials gives a pluriharmonic perturbation. -/
theorem ddbar_lemma_iff_preconnected (hw : IsKahler w) (ha : IsExactForm a) :
    (∃ u : FunR, ddC n X u = a ∧ ∀ v : FunR, ddC n X v = a →
      ∃ c : ℝ, ∀ x, v x = u x + c) ↔ PreconnectedSpace X := by
  constructor
  · rintro ⟨u, hu, h⟩
    apply (potential_unique_iff_preconnected n X).mp
    intro v z he
    obtain ⟨c, hc⟩ := h (u + (v - z)) (by rw [map_add, map_sub, he, sub_self, add_zero, hu])
    refine ⟨c, fun x ↦ ?_⟩
    have hx : u x + (v x - z x) = u x + c := hc x
    exact sub_eq_iff_eq_add'.mp (add_left_cancel hx)
  · intro h
    exact ddbar_lemma hw ha

/-- Comparison of the two notions of exactness. -/
theorem isExactForm_iff_exists_ddC (hw : IsKahler w) :
    IsExactForm a ↔ ∃ u : FunR, a = ddC n X u := by
  constructor
  · intro ha
    obtain ⟨u, hu⟩ := exists_exact_potential hw ha
    exact ⟨u, hu.symm⟩
  · rintro ⟨u, rfl⟩
    exact isExactForm_ddC u

/-- The comparison map to real de Rham cohomology in the paragraph following 2.1. -/
theorem h11ToDeRham_injective (hw : IsKahler w) :
    Function.Injective (h11ToDeRham n X) :=
  (h11ToDeRham_injective_iff n X).mpr fun _ ↦ (isExactForm_iff_exists_ddC hw).mp

end KAWA
