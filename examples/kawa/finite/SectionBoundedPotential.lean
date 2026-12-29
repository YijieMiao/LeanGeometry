module

public import SectionBoundedScalar
public import SectionEndpoint

/-!
# The two potential conjectures on one compact Kähler manifold

Tosatti, KAWA §4.3, pp. 33–34. The smooth approximation formula displayed
on p. 33 is the definition of bounded potentials used in these lectures.
The quantifiers below include every reference metric and representative.
-/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)} {T : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

/-- The bound in Conjecture 4.12 on one interval, for every compatible
density and every solution of (4.1). The background uses the representative
from p. 33, without a positivity hypothesis on the background. -/
@[expose] def ScalarPotentialLower (w₀ : ↥(closedForms n X)) (h₀ : IsKahler w₀) (T : ℝ) : Prop :=
  let α := w₀ - T • ricciForm w₀ h₀
  let b := fun t : ℝ ↦ T⁻¹ • ((T - t) • w₀ + t • α)
  ∀ Ω : PositiveVolume n X, ricciVolume Ω = ricciForm w₀ h₀ →
  ∀ φ : ℝ → FunR, SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T →
    φ 0 = 0 →
    (∀ t ∈ Ico 0 T, IsKahler (b t + ddC n X (φ t)) ∧
      ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
        (kahlerLog (b t + ddC n X (φ t)) Ω x) (Ico 0 T) t) →
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ x : X, -C ≤ φ t x

/-- The conclusion of Conjecture 4.13 for one smooth representative.
The uniform constant precedes the tolerance. -/
@[expose] def HasBoundedPotential (w₀ α : ↥(closedForms n X)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ η : FunR,
    (∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
      -ε * w₀.val e z ![v, Complex.I • v] ≤
        (α + ddC n X η).val e z ![v, Complex.I • v]) ∧
    (⨆ x : X, |η x|) ≤ C

theorem hasBoundedPotential_iff (h₀ : IsKahler w₀) {α : ↥(closedForms n X)} :
    HasBoundedPotential w₀ α ↔ BoundedApprox w₀ α :=
  (boundedApprox_iff_weak h₀).symm

/-- The smooth approximation condition depends only on the class.
Both the test metric and the smooth representative may be changed. -/
theorem hasBoundedPotential_congr (h₀ : IsKahler w₀) {b α β : ↥(closedForms n X)}
    (hb : IsKahler b) (h : classOf n X α = classOf n X β) :
    HasBoundedPotential w₀ α ↔ HasBoundedPotential b β := by
  rw [hasBoundedPotential_iff h₀,hasBoundedPotential_iff hb]
  exact ⟨fun hα ↦ (hα.congr h).change_reference hb,
    fun hβ ↦ (hβ.congr h.symm).change_reference h₀⟩

/-- The full scalar assertion for an existing finite flow is equivalent to
bounded potentials at the endpoint. The density in the forward implication
can be taken to be the initial volume. In the reverse implication it is arbitrary. -/
theorem scalarPotentialLower_iff_endpoint (h₀ : IsKahler w₀) (hT : 0 < T)
    {w : ℝ → ↥(closedForms n X)} (hw : IsKahlerRicciFlow w₀ w T) :
    ScalarPotentialLower w₀ h₀ T ↔ HasBoundedPotential w₀ (w₀ - T • ricciForm w₀ h₀) := by
  let α := w₀ - T • ricciForm w₀ h₀
  let b := fun t : ℝ ↦ T⁻¹ • ((T - t) • w₀ + t • α)
  let χ := T⁻¹ • (α - w₀)
  have hb : b = fun t : ℝ ↦ w₀ + t • χ :=
    funext fun t ↦ ((corrected_background h₀ hT).2 t).1
  have ha : α = w₀ + T • χ := by
    dsimp only [χ]
    rw [smul_inv_smul₀ hT.ne',add_sub_cancel]
  change ScalarPotentialLower w₀ h₀ T ↔ HasBoundedPotential w₀ α
  rw [hasBoundedPotential_iff h₀,ha]
  constructor
  · intro h
    let Ω := kahlerVolume w₀ h₀
    have hχ : ricciVolume Ω = -χ := (corrected_background h₀ hT).1
    obtain ⟨φ,hf,hi,he⟩ :=
      (finite_flow_iff_interpolated_scalar h₀ hT Ω rfl).mp hw
    obtain ⟨C,hC,hc⟩ := h Ω rfl φ hf hi fun t ht ↦ (he t ht).2
    refine (bounded_approx_iff_flow_lower h₀ hT hw Ω hχ).mpr ⟨C,hC,?_⟩
    intro t ht x
    have hd : ∀ s ∈ Ico 0 T, ∀ y : X, HasDerivWithinAt (fun u ↦ φ u y)
        (kahlerLog (w s) Ω y) (Ico 0 T) s := by
      intro s hs
      rw [(he s hs).1]
      exact (he s hs).2.2
    rw [← flowPotential_eq_of_deriv hw.1 hw.2.2.choose Ω hi hd ht]
    exact hc t ht x
  · intro h Ω hΩ φ hf hi he
    have hχ : ricciVolume Ω = -χ := hΩ.trans (corrected_background h₀ hT).1
    have hφ : ∀ t ∈ Ico 0 T, IsKahler (w₀ + t • χ + ddC n X (φ t)) ∧
        ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
          (kahlerLog (w₀ + t • χ + ddC n X (φ t)) Ω x) (Ico 0 T) t := by
      intro t ht
      have hx := he t ht
      have ht' : b t = w₀ + t • χ := congrFun hb t
      rw [← ht']
      exact hx
    have hu := scalar_solution_is_flow hT Ω hχ hf hi hφ
    obtain ⟨C,hC,hc⟩ := (bounded_approx_iff_flow_lower h₀ hT hu Ω hχ).mp h
    refine ⟨C,hC,?_⟩
    intro t ht x
    rw [flowPotential_eq_of_deriv hu.1 hu.2.2.choose Ω hi (fun s hs ↦ (hφ s hs).2) ht]
    exact hc t ht x

end KAWA
