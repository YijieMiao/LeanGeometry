module

public import LeanGeometry.KahlerRicciFlow.ScalarApplication
public import LeanGeometry.KahlerRicciFlow.FiniteBackground

/-!
# Geometric and scalar initial value problems on the finite interval

Tosatti, KAWA §4.2, p. 28, equation (4.1), with the representative
`ω₀ - T Ric(ω₀)` from p. 33. The scalar data recover both positivity
and joint smoothness of the evolving metric, including at time zero.
-/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ χ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

/-- Equivalence for an arbitrary compatible affine background. The prescribed
family need only agree with the scalar reconstruction on the solution interval. -/
theorem finite_flow_iff_affine_scalar (hT : 0 < T) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) :
    IsKahlerRicciFlow w₀ w T ↔
      ∃ φ : ℝ → FunR, SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        φ 0 = 0 ∧ ∀ t ∈ Ico 0 T,
          w t = w₀ + t • χ + ddC n X (φ t) ∧
          IsKahler (w₀ + t • χ + ddC n X (φ t)) ∧
          ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w₀ + t • χ + ddC n X (φ t)) Ω x) (Ico 0 T) t := by
  constructor
  · intro hw
    exact (kahlerRicciFlow_iff_potential hw.1 hw.2.2.choose Ω hχ hT).mp hw
  rintro ⟨φ,hf,hi,he⟩
  have hs : SmoothMetricFamily w T := by
    intro e t z ht hz
    obtain ⟨G,hG,h⟩ := smooth_perturbed_form w₀ χ hf e t z ht hz
    refine ⟨G,hG,?_⟩
    filter_upwards [self_mem_nhdsWithin,h] with p hp heq
    rw [(he p.1 hp.1).1]
    exact heq
  have hp : ∀ t ∈ Ico 0 T, IsKahler (w t) := by
    intro t ht
    rw [(he t ht).1]
    exact (he t ht).2.1
  exact (kahlerRicciFlow_iff_potential hs hp Ω hχ hT).mpr ⟨φ,hf,hi,he⟩

/-- Equation (4.1) in its interpolated form. The density may be any smooth
positive volume form with the prescribed Ricci form. -/
theorem finite_flow_iff_interpolated_scalar (h₀ : IsKahler w₀) (hT : 0 < T)
    (Ω : PositiveVolume n X) (hΩ : ricciVolume Ω = ricciForm w₀ h₀) :
    let α := w₀ - T • ricciForm w₀ h₀
    let b := fun t : ℝ ↦ T⁻¹ • ((T - t) • w₀ + t • α)
    IsKahlerRicciFlow w₀ w T ↔
      ∃ φ : ℝ → FunR, SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        φ 0 = 0 ∧ ∀ t ∈ Ico 0 T,
          w t = b t + ddC n X (φ t) ∧ IsKahler (b t + ddC n X (φ t)) ∧
          ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (b t + ddC n X (φ t)) Ω x) (Ico 0 T) t := by
  intro α b
  let u := T⁻¹ • (α - w₀)
  have hu : ricciVolume Ω = -u := hΩ.trans (corrected_background h₀ hT).1
  have hi : b = fun t : ℝ ↦ w₀ + t • u :=
    funext fun t ↦ ((corrected_background h₀ hT).2 t).1
  rw [hi]
  exact finite_flow_iff_affine_scalar hT Ω hu

end KAWA
