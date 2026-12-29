module

import SectionWeightedRicci
import Mathlib.Util.AssertNoSorry

/-! # Literal Ricci representative and interpolation in the geometric counterexample -/

noncomputable section
namespace KAWA.Ruled
open Set Filter IsManifold Matrix
open scoped ContDiff Manifold Topology ENNReal ComplexOrder MatrixOrder
local notation "V" => (Fin 2 → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ,V), Surface; 𝓘(ℝ,ℝ), ℝ⟯
variable {p q : ↥(closedForms 2 Surface)} {s ν : ℝ}
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
open MeasureTheory
private local instance : MeasurableSpace Surface := borel Surface

example {β : ↥(closedForms 2 Surface)} (he : classOf 2 Surface q = classOf 2 Surface β) :
    ∃ v : FunR, q = β + ddC 2 Surface v ∧ ∀ x, v x ≤ 0 :=
  nonpositive_change he

example (hp : IsKahler p) (hs : 0 < s) (v : FunR) (hv : ∀ x, v x ≤ 0) :
    let F := fun x ↦ poleLog s x + (v x : WithBot ℝ)
    UpperSemicontinuous F ∧ (∀ x, F x ≤ 0) ∧
    (∀ x, F x = ⊥ ↔ x ∈ range exceptional) ∧
    (∀ x, F x ≠ ⊥ → ContinuousAt F x ∧
      ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (fun y ↦ (F y).unbotD 0) x) ∧
    (∀ Ω : PositiveVolume 2 Surface, Integrable (fun x ↦ (F x).unbotD 0) (positiveVolumeMeasure hp Ω) ∧
      ∀ᵐ x ∂positiveVolumeMeasure hp Ω, F x ≠ ⊥) ∧
    ∀ x ∉ range exceptional, ∀ᶠ y in 𝓝 x, (F y).unbotD 0 = Real.log (poleWeight s y) + v y :=
  shifted_pole_properties hp hs v hv

example (hs : 0 < s) (v : FunR) (he : (2*s) • ambientForm = q + ddC 2 Surface v)
    (r : ℝ) (η : FunR) (e : Chart 2 Surface) (y : V) (hy : y ∈ e.val.target)
    (hx : e.val.symm y ∉ range exceptional) :
    let F := fun x ↦ r * (poleLog s x + (v x : WithBot ℝ)).unbotD 0 + (1-r) * η x
    let G := fun x ↦ r * Real.log (poleWeight s x) + (1-r) * (η - v) x
    metricMatrix q e y + leviMatrix (fderiv ℝ (fderiv ℝ (F ∘ e.val.symm)) y) =
      metricMatrix ((2*s) • ambientForm) e y +
        leviMatrix (fderiv ℝ (fderiv ℝ (G ∘ e.val.symm)) y) :=
  shifted_weighted_levi hs v he r η e y hy hx

example (hp : IsKahler p) (he : classOf 2 Surface p = (4 : ℝ) • a - b) :
    let T := 1 / (2 * Real.pi)
    let s := (4 * Real.pi)⁻¹
    let α := (2*s) • ambientForm
    let β := p - T • ricciForm p hp
    let B := fun t : ℝ ↦ T⁻¹ • ((T - t) • p + t • β)
    let Ω := kahlerVolume p hp
    let U := (surfaceNullLocus α)ᶜ
    0 < T ∧ flowTime p = ENNReal.ofReal T ∧ classOf 2 Surface β = a ∧
    topPowerIntegral hp β = 1 ∧ IsNefAndBig hp (classOf 2 Surface β) ∧
    classOf 2 Surface α = classOf 2 Surface β ∧ surfaceNullLocus α = range exceptional ∧
    ∃ (u : FunR) (ε : ℝ) (w : ℝ → ↥(closedForms 2 Surface)),
      α = β + ddC 2 Surface u ∧ (∀ x, u x ≤ 0) ∧ 0 < ε ∧
      IsForwardMaximal p w (ENNReal.ofReal T) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hp w t) ∧
      let ψ := fun x ↦ poleLog s x + (u x : WithBot ℝ)
      UpperSemicontinuous ψ ∧ (∀ x, ψ x ≤ 0) ∧
      (∀ x, ψ x = ⊥ ↔ x ∈ surfaceNullLocus α) ∧
      (∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
        ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x) ∧
      (∀ Θ : PositiveVolume 2 Surface,
        Integrable (fun x ↦ (ψ x).unbotD 0) (positiveVolumeMeasure hp Θ) ∧
        ∀ᵐ x ∂positiveVolumeMeasure hp Θ, ψ x ≠ ⊥) ∧
      (∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∈ U →
        ε • metricMatrix p e z ≤ metricMatrix β e z +
          leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z)) ∧
      (∃ φ : ℝ → FunR, SmoothScalarFamily (n := 2) (fun y : Surface × ℝ ↦ φ y.2 y.1) T ∧
        φ 0 = 0 ∧
        (∀ t ∈ Ico 0 T, w t = B t + ddC 2 Surface (φ t) ∧ IsKahler (B t + ddC 2 Surface (φ t)) ∧
          ∀ x : Surface, HasDerivWithinAt (fun r ↦ φ r x)
            (kahlerLog (B t + ddC 2 Surface (φ t)) Ω x) (Ico 0 T) t) ∧
        ∀ ν : ℝ, 0 < ν → ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ x ∈ U,
          ν * (ψ x).unbotD 0 - C ≤ φ t x) ∧
      ∀ ν : ℝ, 2 ≤ ν →
        (∃ ρ : FunR, IsKahler (β + ddC 2 Surface ρ + (ν * ε) • p)) ∧
        ∀ ρ : FunR,
          let f := fun y ↦ ν * (ψ y).unbotD 0 + (1 - ν) * ρ y
          (¬ ∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∈ U →
            (ν^2 * ε) • metricMatrix p e z ≤ metricMatrix β e z +
              leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z)) ∧
          ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (T - δ) (T + δ),
            ∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∈ U →
              (ν^2 * ε / 2) • metricMatrix p e z ≤ metricMatrix (B t) e z +
                leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z) :=
  weighted_ricci_obstruction hp he

/-- An unconditional witness to the failed implication with ν = 2.
The actual Ricci representative, pole, initial metric and barrier constant
are common to the valid hypotheses and the two failures. -/
example :
    let T := 1 / (2 * Real.pi)
    ∃ (b₀ : ↥(closedForms 2 Surface)) (h₀ : IsKahler b₀)
      (w : ℝ → ↥(closedForms 2 Surface)) (ψ : Surface → WithBot ℝ) (ε : ℝ),
      let β := b₀ - T • ricciForm b₀ h₀
      let B := fun t : ℝ ↦ T⁻¹ • ((T - t) • b₀ + t • β)
      IsForwardMaximal b₀ w (ENNReal.ofReal T) ∧
      IsNefAndBig h₀ (classOf 2 Surface β) ∧ topPowerIntegral h₀ β = 1 ∧ 0 < ε ∧
      UpperSemicontinuous ψ ∧ (∀ x, ψ x ≤ 0) ∧
      (∀ x, ψ x = ⊥ ↔ x ∈ range exceptional) ∧
      (∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
        ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x) ∧
      (∀ Ω : PositiveVolume 2 Surface, Integrable (fun x ↦ (ψ x).unbotD 0) (positiveVolumeMeasure h₀ Ω) ∧
        ∀ᵐ x ∂positiveVolumeMeasure h₀ Ω, ψ x ≠ ⊥) ∧
      (∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∉ range exceptional →
        ε • metricMatrix b₀ e z ≤ metricMatrix β e z +
          leviMatrix (fderiv ℝ (fderiv ℝ ((fun x ↦ (ψ x).unbotD 0) ∘ e.val.symm)) z)) ∧
      (∃ ρ : FunR, IsKahler (β + ddC 2 Surface ρ + (2 * ε) • b₀)) ∧
      ∀ ρ : FunR,
        let f := fun y ↦ 2 * (ψ y).unbotD 0 + (1 - 2) * ρ y
        (¬ ∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∉ range exceptional →
          ((2 : ℝ)^2 * ε) • metricMatrix b₀ e z ≤ metricMatrix β e z +
            leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z)) ∧
        ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (T - δ) (T + δ),
          ∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∉ range exceptional →
            ((2 : ℝ)^2 * ε / 2) • metricMatrix b₀ e z ≤ metricMatrix (B t) e z +
              leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z) := by
  intro T
  obtain ⟨b₀,h₀,hc⟩ := example_4_2_initial
  obtain ⟨_,_,_,hsq,hb,_,hn,u,ε,w,_,_,hε,hw,_,husc,hneg,hpole,hsm,hi,hbar,_,hfail⟩ :=
    weighted_ricci_obstruction h₀ hc
  rw [hn] at hpole hbar hfail
  obtain ⟨ha,h⟩ := hfail 2 le_rfl
  exact ⟨b₀,h₀,w,_,ε,hw,hb,hsq,hε,husc,hneg,hpole,hsm,hi,hbar,ha,h⟩

assert_no_sorry nonpositive_change
#print axioms nonpositive_change
assert_no_sorry shifted_pole_properties
#print axioms shifted_pole_properties
assert_no_sorry shifted_weighted_levi
#print axioms shifted_weighted_levi
assert_no_sorry weighted_ricci_obstruction
#print axioms weighted_ricci_obstruction

end KAWA.Ruled
