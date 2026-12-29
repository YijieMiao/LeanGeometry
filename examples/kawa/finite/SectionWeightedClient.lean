module

import SectionWeightedExample
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.NormNum

/-! # KAWA p. 34. The geometric counterexample and its corrected estimate -/

noncomputable section
namespace KAWA.Ruled
open Set Filter IsManifold Matrix
open scoped ContDiff Manifold Topology ENNReal ComplexOrder MatrixOrder
local notation "V" => (Fin 2 → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ,V), Surface; 𝓘(ℝ,ℝ), ℝ⟯
variable {p q : ↥(closedForms 2 Surface)} {s ν : ℝ}
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
open MeasureTheory
private local instance : MeasurableSpace Surface := borel Surface

example (r : ℝ) (x : Surface) :
    poleLog r x = if poleWeight r x = 0 then ⊥ else (↑(Real.log (poleWeight r x)) : WithBot ℝ) :=
  rfl

example (h : 0 < s) (x : Surface) : singularExp (poleLog s x) = poleWeight s x :=
  singularExp_poleLog h x

example (h : 0 < s) : UpperSemicontinuous (poleLog s) := poleLog_usc h

example (h : 0 < s) (x : Surface) : poleLog s x ≤ 0 := poleLog_nonpos h x

example (h : 0 < s) (x : Surface) : poleLog s x = ⊥ ↔ x ∈ range exceptional :=
  poleLog_bot_iff h x

example (h : 0 < s) {x : Surface} (hx : x ∉ range exceptional) :
    poleLog s x = ↑(Real.log (poleWeight s x)) :=
  poleLog_eq h hx

example (h : 0 < s) {x : Surface} (hx : x ∉ range exceptional) :
    ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (Real.log ∘ poleWeight s) x ∧
    ∀ᶠ y in 𝓝 x, poleLog s y = ↑(Real.log (poleWeight s y)) :=
  poleLog_smooth_off h hx

example (r : ℝ) : (fun x ↦ (poleLog r x).unbotD 0) = Real.log ∘ poleWeight r :=
  poleLog_unbot r

example (h : 0 < s) (x : Surface) (hx : poleLog s x ≠ ⊥) :
    ContinuousAt (poleLog s) x ∧
    ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (fun y ↦ (poleLog s y).unbotD 0) x :=
  poleLog_regular h x hx

example (hq : IsKahler q) (Ω : PositiveVolume 2 Surface) (h : 0 < s) :
    Integrable (fun x ↦ (poleLog s x).unbotD 0) (positiveVolumeMeasure hq Ω) ∧
      ∀ᵐ x ∂positiveVolumeMeasure hq Ω, poleLog s x ≠ ⊥ :=
  poleLog_integrable hq Ω h

example (h : 0 < s) (r : ℝ) (u : FunR) (e : Chart 2 Surface) (y : V)
    (hy : y ∈ e.val.target) (hx : e.val.symm y ∉ range exceptional) :
    let F := fun x ↦ r * Real.log (poleWeight s x) + (1 - r) * u x
    leviMatrix (fderiv ℝ (fderiv ℝ (F ∘ e.val.symm)) y) =
      metricMatrix (r • (s • (baseForm - ambientForm)) + (1 - r) • ddC 2 Surface u) e y :=
  weighted_pole_levi h r u e y hy hx

example (hq : IsKahler q) (h : 0 < s) (hν : 2 ≤ ν) (u : FunR) {r : ℝ} (hr : 0 < r) :
    let F := fun x ↦ ν * Real.log (poleWeight s x) + (1 - ν) * u x
    ¬ ∀ (e : Chart 2 Surface) y, y ∈ e.val.target → e.val.symm y ∉ range exceptional →
      r • metricMatrix q e y ≤ metricMatrix ((2*s) • ambientForm) e y +
        leviMatrix (fderiv ℝ (fderiv ℝ (F ∘ e.val.symm)) y) :=
  weighted_pole_obstruction hq h hν u hr

example (hp : IsKahler p) (h : classOf 2 Surface p = (4 : ℝ) • a - b) :
    let T := 1 / (2 * Real.pi)
    let s := (4 * Real.pi)⁻¹
    let α := (2*s) • ambientForm
    let ψ := poleLog s
    let U := (surfaceNullLocus α)ᶜ
    0 < T ∧ 0 < s ∧ flowTime p = ENNReal.ofReal T ∧
    classOf 2 Surface α = a ∧ topPowerIntegral hp α = 1 ∧
    IsNefAndBig hp (classOf 2 Surface α) ∧ surfaceNullLocus α = range exceptional ∧
    UpperSemicontinuous ψ ∧ (∀ x, ψ x ≤ 0) ∧
    (∀ x, ψ x = ⊥ ↔ x ∈ surfaceNullLocus α) ∧
    (∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x) ∧
    (∀ Θ : PositiveVolume 2 Surface,
      Integrable (fun x ↦ (ψ x).unbotD 0) (positiveVolumeMeasure hp Θ) ∧
      ∀ᵐ x ∂positiveVolumeMeasure hp Θ, ψ x ≠ ⊥) ∧
    ∃ (w : ℝ → ↥(closedForms 2 Surface)) (χ : ↥(closedForms 2 Surface))
      (Ω : PositiveVolume 2 Surface) (ε : ℝ),
      IsForwardMaximal p w (ENNReal.ofReal T) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hp w t) ∧
      ricciVolume Ω = -χ ∧ p + T • χ = α ∧ 0 < ε ∧
      (∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∈ U →
        ε • metricMatrix p e z ≤ metricMatrix α e z +
          leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z)) ∧
      (∀ ν : ℝ, 0 < ν →
        let μ := min 1 ν
        ∃ ρ : FunR, IsKahler (α + ddC 2 Surface ρ + (μ * ε) • p) ∧
          let f := fun y ↦ μ * (ψ y).unbotD 0 + (1 - μ) * ρ y
          (∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∈ U →
            (μ^2 * ε) • metricMatrix p e z ≤ metricMatrix α e z +
              leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z)) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (T - δ) (T + δ),
            ∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∈ U →
              (μ^2 * ε / 2) • metricMatrix p e z ≤ metricMatrix (p + t • χ) e z +
                leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z)) ∧
      (∃ φ : ℝ → FunR, SmoothScalarFamily (n := 2) (fun y : Surface × ℝ ↦ φ y.2 y.1) T ∧
        φ 0 = 0 ∧
        (∀ t ∈ Ico 0 T, w t = p + t • χ + ddC 2 Surface (φ t) ∧
          IsKahler (p + t • χ + ddC 2 Surface (φ t)) ∧
          ∀ x : Surface, HasDerivWithinAt (fun r ↦ φ r x)
            (kahlerLog (p + t • χ + ddC 2 Surface (φ t)) Ω x) (Ico 0 T) t) ∧
        ∀ ν : ℝ, 0 < ν → ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ x ∈ U,
          ν * (ψ x).unbotD 0 - C ≤ φ t x) ∧
      ∀ ν : ℝ, 2 ≤ ν →
        (∃ ρ : FunR, IsKahler (α + ddC 2 Surface ρ + (ν * ε) • p)) ∧
        ∀ ρ : FunR,
          let f := fun y ↦ ν * (ψ y).unbotD 0 + (1 - ν) * ρ y
          (¬ ∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∈ U →
            (ν^2 * ε) • metricMatrix p e z ≤ metricMatrix α e z +
              leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z)) ∧
          ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (T - δ) (T + δ),
            ∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∈ U →
              (ν^2 * ε / 2) • metricMatrix p e z ≤ metricMatrix (p + t • χ) e z +
                leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z) :=
  weighted_example_4_2 hp h

/-- In particular ν = 2 works on an actual maximal noncollapsed solution.
Even allowing arbitrary smooth functions fails to give (4.5). -/
example :
    let T := 1 / (2 * Real.pi)
    let s := (4 * Real.pi)⁻¹
    let ψ := poleLog s
    let α := (2*s) • ambientForm
    ∃ (b₀ : ↥(closedForms 2 Surface)) (h₀ : IsKahler b₀)
      (v : ℝ → ↥(closedForms 2 Surface)) (χ : ↥(closedForms 2 Surface)) (ε : ℝ),
      IsForwardMaximal b₀ v (ENNReal.ofReal T) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol h₀ v t) ∧
      b₀ + T • χ = α ∧ IsNefAndBig h₀ (classOf 2 Surface α) ∧ 0 < ε ∧
      (∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∉ surfaceNullLocus α →
        ε • metricMatrix b₀ e z ≤ metricMatrix α e z +
          leviMatrix (fderiv ℝ (fderiv ℝ ((fun x ↦ (ψ x).unbotD 0) ∘ e.val.symm)) z)) ∧
      (∃ ρ : FunR, IsKahler (α + ddC 2 Surface ρ + (2 * ε) • b₀)) ∧
      ¬ ∃ (ρ : FunR) (δ : ℝ), 0 < δ ∧ ∀ t ∈ Icc (T - δ) (T + δ),
        ∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∉ surfaceNullLocus α →
          (2 * ε) • metricMatrix b₀ e z ≤ metricMatrix (b₀ + t • χ) e z +
            leviMatrix (fderiv ℝ (fderiv ℝ
              ((fun x ↦ 2 * (ψ x).unbotD 0 - ρ x) ∘ e.val.symm)) z) := by
  intro T r ψ α
  obtain ⟨p,hp,h⟩ := example_4_2_initial
  obtain ⟨_,_,_,_,_,hb,_,_,_,_,_,_,v,χ,Ω,ε,hv,hvol,_,he,hε,hbar,_,_,hfail⟩ :=
    weighted_example_4_2 hp h
  obtain ⟨ha,hn⟩ := hfail 2 le_rfl
  refine ⟨p,hp,v,χ,ε,hv,hvol,he,hb,hε,hbar,ha,?_⟩
  rintro ⟨ρ,δ,hδ,hest⟩
  refine (hn ρ).2 ⟨δ,hδ,?_⟩
  have hh : (2 : ℝ)^2 * ε / 2 = 2 * ε := by ring
  rw [hh,show (1 : ℝ) - 2 = -1 by norm_num]
  simp only [neg_one_mul,sub_eq_add_neg] at hest ⊢
  exact hest

assert_no_sorry poleLog
#print axioms poleLog
assert_no_sorry singularExp_poleLog
#print axioms singularExp_poleLog
assert_no_sorry poleLog_usc
#print axioms poleLog_usc
assert_no_sorry poleLog_nonpos
#print axioms poleLog_nonpos
assert_no_sorry poleLog_bot_iff
#print axioms poleLog_bot_iff
assert_no_sorry poleLog_eq
#print axioms poleLog_eq
assert_no_sorry poleLog_smooth_off
#print axioms poleLog_smooth_off
assert_no_sorry poleLog_unbot
#print axioms poleLog_unbot
assert_no_sorry poleLog_regular
#print axioms poleLog_regular
assert_no_sorry weighted_pole_levi
#print axioms weighted_pole_levi
assert_no_sorry weighted_pole_obstruction
#print axioms weighted_pole_obstruction
assert_no_sorry poleLog_integrable
#print axioms poleLog_integrable
assert_no_sorry weighted_example_4_2
#print axioms weighted_example_4_2

end KAWA.Ruled
