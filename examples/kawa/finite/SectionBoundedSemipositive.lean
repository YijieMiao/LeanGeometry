module

public import SectionBoundedEquivalence
public import SectionNoncollapse

/-! # Semipositive representatives and the estimates of KAWA §4.3

A linear choice of smooth representatives taking the Kähler cone into
Kähler forms takes its closure into smooth semipositive forms. This
criterion uses no projectivity or integrality.
-/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b a : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "V" => (Fin n → ℂ)
set_option maxHeartbeats 1400000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

/-- A smooth real closed representative nonnegative on every complex line. -/
@[expose] def HasSemipositiveRepresentative (n : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] (c : H11 n X) : Prop :=
  ∃ β : ↥(closedForms n X), classOf n X β = c ∧
    ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : Fin n → ℂ,
      0 ≤ β.val e z ![v,Complex.I • v]

theorem HasSemipositiveRepresentative.bounded (hb : IsKahler b)
    (h : HasSemipositiveRepresentative n X (classOf n X a)) :
    HasBoundedPotential b a := by
  obtain ⟨β,he,hβ⟩ := h
  exact (hasBoundedPotential_iff hb).mpr (bounded_approx_of_semipositive_rep hb he.symm hβ)

theorem HasSemipositiveRepresentative.nef (hb : IsKahler b) {c : H11 n X}
    (h : HasSemipositiveRepresentative n X c) : IsNef n X c := by
  obtain ⟨β,he,hβ⟩ := h
  rw [← he,nef_iff n X b β hb]
  intro ε hε
  refine ⟨0,?_⟩
  rw [map_zero,add_zero]
  exact fun e z hz v hv ↦ add_pos_of_nonneg_of_pos (hβ e z hz v) (mul_pos hε (hb e z hz v hv))

/-- Semipositivity of the endpoint suffices for 4.12. The solution and
compatible volume form are quantified inside the estimate. -/
theorem scalar_lower_of_semipositive (hb : IsKahler b) (ht : 0 < T)
    (h : HasSemipositiveRepresentative n X
      (classOf n X b - (2 * Real.pi * T) • firstChernClass b hb)) :
    ScalarPotentialLower b hb T := by
  rw [← finite_representative_class hb T] at h
  unfold ScalarPotentialLower
  intro α p Ω hΩ φ hf hi he
  let v := fun t : ℝ ↦ p t + ddC n X (φ t)
  have hv : IsKahlerRicciFlow b v T :=
    (finite_flow_iff_interpolated_scalar hb ht Ω hΩ).mpr
      ⟨φ,hf,hi,fun t h' ↦ ⟨rfl,he t h'⟩⟩
  exact (scalarPotentialLower_iff_endpoint hb ht hv).mpr (h.bounded hb) Ω hΩ φ hf hi he

omit [T2Space X] [CompactSpace X] in
private def evalLine (e : Chart n X) (z v : V) : ↥(closedForms n X) →ₗ[ℝ] ℝ where
  toFun β := β.val e z ![v,Complex.I • v]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- When the cone has a linear section by Kähler forms, every nef class
has a smooth semipositive representative. -/
theorem semipositive_of_linear_section (σ : H11 n X →ₗ[ℝ] ↥(closedForms n X))
    (he : ∀ p, classOf n X (σ p) = p)
    (hk : ∀ p ∈ kahlerCone n X, IsKahler (σ p))
    {c : H11 n X} (hc : IsNef n X c) :
    HasSemipositiveRepresentative n X c := by
  let := moduleTopology ℝ (H11 n X)
  refine ⟨σ c,he c,?_⟩
  intro e z hz v
  by_cases hv : v = 0
  · subst v
    rw [ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) (by rfl)]
  let L := (evalLine e z v).comp σ
  have hl : Continuous L := IsModuleTopology.continuous_of_linearMap L
  have hs : (kahlerCone n X : Set (H11 n X)) ⊆ {p : H11 n X | 0 ≤ L p} :=
    fun p hp ↦ (hk p hp e z hz v hv).le
  exact closure_minimal hs (isClosed_le continuous_const hl) hc

/-- The two estimates of 4.12 and 4.13 follow together whenever all nef
classes have smooth semipositive representatives. The approximation is
obtained without using the extra Chern-class condition. -/
theorem potential_bounds_of_semipositive_nef
    (h : ∀ c : H11 n X, IsNef n X c → HasSemipositiveRepresentative n X c) :
    (∀ (p : ↥(closedForms n X)) (hp : IsKahler p) (S : ℝ), 0 < S →
      ScalarPotentialLower p hp S) ∧
    (∀ (p : ↥(closedForms n X)), IsKahler p → ∀ α : ↥(closedForms n X),
      IsNef n X (classOf n X α) → HasBoundedPotential p α) :=
  ⟨proposition_4_14.mpr fun _ hp _ hn _ ↦ (h _ hn).bounded hp,
    fun _ hp _ hn ↦ (h _ hn).bounded hp⟩

end KAWA
