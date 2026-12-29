module

import KAWAYau

import RLimit
import Mathlib.Util.AssertNoSorry

open KAWA KAWA.Yau KAWA.CT KAWA.Mass
open DifferentialGeometry MeasureTheory Set Filter
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology ComplexOrder MatrixOrder
set_option maxHeartbeats 2200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
attribute [local instance] realEuclideanModel_manifold

section
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {p α : ↥(closedForms 1 X)}
local notation "V" => (Fin 1 → ℂ)
local notation "Sm" => C^∞⟮𝓘(ℝ, Fin 1 → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

example (hp : IsKahler p) (hv : 0 < topPowerIntegral hp α) : integralNull α = ∅ :=
  curve_integralNull_empty hp hv

example (hp : IsKahler p) (hv : 0 < topPowerIntegral hp α) :
    ∃ (u : Sm) (ε : ℝ), 0 < ε ∧ (∀ x, u x ≤ 0) ∧ IsKahler (α + ddC 1 X u) ∧
      IsKahler (α + ddC 1 X u + (-ε) • p) :=
  curve_positive hp hv

example (hp : IsKahler p) (_h : IsNef 1 X (classOf 1 X α)) (hv : 0 < topPowerIntegral hp α) :
    ∃ (ψ : X → WithBot ℝ) (ε : ℝ), 0 < ε ∧ (∀ x, ψ x ≤ 0) ∧
      {x | ψ x = ⊥} = integralNull α ∧ UpperSemicontinuous ψ ∧
      (∀ Ω : PositiveVolume 1 X,
        Integrable (fun x ↦ (ψ x).unbotD 0) (positiveVolumeMeasure hp Ω) ∧
        ∀ᵐ x ∂positiveVolumeMeasure hp Ω, ψ x ≠ ⊥) ∧
      (∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
        ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x) ∧
      ∀ (e : Chart 1 X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
        ε • metricMatrix p e z ≤ metricMatrix α e z +
          leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z) :=
  curve_barrier hp hv

example (hp : IsKahler p) {w : ℝ → ↥(closedForms 1 X)} {T : ℝ} (hw : IsKahlerRicciFlow p w T)
    (hT : 0 < T) (hc : classOf 1 X α = classOf 1 X p - (2 * Real.pi * T) • firstChernClass p hp)
    (hv : 0 < topPowerIntegral hp α) :
    singularitySet w T = ∅ := by
  obtain ⟨ψ, ε, hε, _, he, hu, _, hs, hpos⟩ := curve_barrier hp hv
  have hN := curve_integralNull_empty hp hv
  have h := convergence_from_barrier hp hw hT hc ψ hu hs hε hpos he.subset
    (hN.symm ▸ isClosed_empty) (by rw [hN]; exact empty_ne_univ)
  exact eq_empty_of_subset_empty (h.1.trans hN.subset)
end

section
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "Sm" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

example [Nonempty X] (u : Sm) :
    ∃ (v : Sm) (b : ℝ), (∀ x, v x = u x - b) ∧ ddC n X v = ddC n X u ∧
      (∀ x, v x ≤ 0) ∧ ∃ x, v x = 0 :=
  normalize_max u

example (hp : IsKahler p) (v w : Sm) (A c L b m : ℝ) (hA : 0 < A) (hc : 0 < c)
    (hmb : m ≤ b) (hm : ∀ x, m ≤ v x + b) (hw : ∀ x, w x = Real.exp (-A * (v x + b - m)))
    (hl : (∫ x, |v x| ∂μ(hp)) ≤ L) (hi : c ≤ ∫ x, w x ∂μ(hp)) :
    b - m ≤ (L + μ(hp).real univ * (1 / A)) / c :=
  osc_of_exp_mass hp v w hA hc hmb hm hw hl hi

example (hp : IsKahler p) (hq : IsKahler q) (x : X) :
    volumeLogRatio (kahlerVolume p hp) (kahlerVolume q hq) x =
      -Real.log (relativeDet hp q x) :=
  reverse_log hp hq x

example [NeZero n] [Nonempty X] (hp : IsKahler p) (F : Sm) (O : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : ℝ, 0 < k → ∀ (u : Sm) (q : ↥(closedForms n X)),
      ∀ hq : IsKahler q, q = p + ddC n X u →
      (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
      (∀ x y, u x - u y ≤ O) →
      (∀ x, metricTrace hp q x ≤ C ∧ metricTrace hq p x ≤ C) ∧
      ∀ (e : Chart n X) (z : V), z ∈ e.val.target → ∀ v : V,
        q.val e z ![v,Complex.I • v] ≤ C * p.val e z ![v,Complex.I • v] ∧
        p.val e z ![v,Complex.I • v] ≤ C * q.val e z ![v,Complex.I • v] :=
  equivalent_of_osc hp F O

example (hp : IsKahler p) (u : Sm) (A m : ℝ) (hA : 0 < A) :
    ∃ w : Sm, (∀ x, w x = Real.exp (-A * (u x - m))) ∧
      ∀ x, -(A * w x) * complexLaplacian hp u x ≤ complexLaplacian hp w x :=
  exp_lower hp u A m hA

example [NeZero n] [Nonempty X] (hp : IsKahler p) (F : Sm) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : ℝ, 0 < k →
      ∀ (u : Sm) (q : ↥(closedForms n X)), IsKahler q → q = p + ddC n X u →
      (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
      ∃ (w : Sm) (m : ℝ), (∀ x, m ≤ u x) ∧
        (∀ x, w x = Real.exp (-A * (u x - m))) ∧
        (∀ x, 0 ≤ w x) ∧ (∃ x, w x = 1) ∧ ∀ x, -D ≤ complexLaplacian hp w x :=
  exponential_control hp F

example {Z : Type*} [TopologicalSpace Z] {ψ : Z → EReal}
    (hψ : UpperSemicontinuous ψ) (ht : ∀ z, ψ z ≠ ⊤) :
    ∃ u : Z → WithBot ℝ, UpperSemicontinuous u ∧ (∀ x, u x = ⊥ ↔ ψ x = ⊥) ∧
      ∀ x, (u x).unbotD 0 = (ψ x).toReal :=
  to_withBot hψ ht

variable [NeZero n] [ConnectedSpace X]

example (hp : IsKahler p) (f : Sm) (hm : (∫ x, f x ∂μ(hp)) = 0) :
    ∃ u : Sm, ∀ x, complexLaplacian hp u x = f x :=
  smooth_centered hp f hm

open scoped ENNReal in
example (hp : IsKahler p) (ν : Measure X) (a ρ : Sm)
    (hm : (∫ x, ρ x ∂μ(hp)) = ∫ x, a x ∂μ(hp))
    (P : X → ℝ≥0∞) (hP : LowerSemicontinuous P) (hf : ∀ᵐ x ∂μ(hp), P x ≠ ⊤)
    (hi : Integrable (fun x ↦ (P x).toReal) μ(hp))
    (he : ∀ g : Sm, 2 * (∫ y, complexLaplacian hp g y * (P y).toReal ∂μ(hp)) =
      (∫ y, g y * ρ y ∂μ(hp)) - ∫ x, g x ∂ν) :
    ∃ ψ : X → EReal, UpperSemicontinuous ψ ∧ (∀ x, ψ x ≠ ⊤) ∧
      (∀ᵐ x ∂μ(hp), ψ x ≠ ⊥) ∧ Integrable (fun x ↦ (ψ x).toReal) μ(hp) ∧
      ∀ g : Sm, (∫ x, complexLaplacian hp g x * (ψ x).toReal ∂μ(hp)) =
        (∫ x, g x ∂ν) - ∫ x, g x * a x ∂μ(hp) :=
  balance hp ν a ρ hm P hP hf hi he

example (hp : IsKahler p) (ν : Measure X) [IsFiniteMeasure ν] (a : Sm)
    (hm : ν.real univ = ∫ x, a x ∂μ(hp)) (H : ℝ → X → X → ℝ)
    (hc : ContinuousOn (fun p : ℝ × X × X ↦ H p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    (hn : ∀ t : ℝ, 0 < t → ∀ x y, 0 ≤ H t x y)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, (∫ y, H t x y ∂μ(hp)) = 1)
    (ρ : Sm)
    (hρ : ∀ g : Sm, (∫ x, ∫ y, H 1 x y * g y ∂μ(hp) ∂ν) =
        ∫ y, g y * ρ y ∂μ(hp))
    (hpair : ∀ (g : Sm) (x : X),
      2 * (∫ t in Ioc (0 : ℝ) 1, ∫ y, H t x y * complexLaplacian hp g y ∂μ(hp)) =
        (∫ y, H 1 x y * g y ∂μ(hp)) - g x) :
    ∃ ψ : X → EReal, UpperSemicontinuous ψ ∧ (∀ x, ψ x ≠ ⊤) ∧
      (∀ᵐ x ∂μ(hp), ψ x ≠ ⊥) ∧ Integrable (fun x ↦ (ψ x).toReal) μ(hp) ∧
      ∀ g : Sm, (∫ x, complexLaplacian hp g x * (ψ x).toReal ∂μ(hp)) =
        (∫ x, g x ∂ν) - ∫ x, g x * a x ∂μ(hp) :=
  integrated_balance hp ν a hm H hc hn hh ρ hρ hpair

example (hp : IsKahler p) (t : ℝ) (hr : HasLocalRealization hp α t)
    (hs : ∀ ν : Measure X, IsFiniteMeasure ν → ν.real univ = ∫ x, metricTrace hp α x ∂μ(hp) →
      ∃ ψ : X → EReal, UpperSemicontinuous ψ ∧ (∀ x, ψ x ≠ ⊤) ∧
        (∀ᵐ x ∂μ(hp), ψ x ≠ ⊥) ∧ Integrable (fun x ↦ (ψ x).toReal) μ(hp) ∧
        ∀ g : Sm, (∫ x, complexLaplacian hp g x * (ψ x).toReal ∂μ(hp)) =
          (∫ x, g x ∂ν) - ∫ x, g x * metricTrace hp α x ∂μ(hp)) :
    ∃ ψ : X → WithBot ℝ, RepresentsCurrent hp α t ψ :=
  identify_potential hp hr hs
end
assert_no_sorry KAWA.Yau.curve_integralNull_empty
#print axioms KAWA.Yau.curve_integralNull_empty
assert_no_sorry KAWA.Yau.curve_positive
#print axioms KAWA.Yau.curve_positive
assert_no_sorry KAWA.Yau.curve_barrier
#print axioms KAWA.Yau.curve_barrier
assert_no_sorry KAWA.Yau.normalize_max
#print axioms KAWA.Yau.normalize_max
assert_no_sorry KAWA.Yau.osc_of_exp_mass
#print axioms KAWA.Yau.osc_of_exp_mass
assert_no_sorry KAWA.Yau.reverse_log
#print axioms KAWA.Yau.reverse_log
assert_no_sorry KAWA.Yau.equivalent_of_osc
#print axioms KAWA.Yau.equivalent_of_osc
assert_no_sorry KAWA.Yau.exp_lower
#print axioms KAWA.Yau.exp_lower
assert_no_sorry KAWA.Yau.exponential_control
#print axioms KAWA.Yau.exponential_control
assert_no_sorry KAWA.Yau.to_withBot
#print axioms KAWA.Yau.to_withBot
assert_no_sorry KAWA.Yau.smooth_centered
#print axioms KAWA.Yau.smooth_centered
assert_no_sorry KAWA.Yau.balance
#print axioms KAWA.Yau.balance
assert_no_sorry KAWA.Yau.integrated_balance
#print axioms KAWA.Yau.integrated_balance
assert_no_sorry KAWA.Yau.identify_potential
#print axioms KAWA.Yau.identify_potential
assert_no_sorry KAWA.Yau.RepresentsCurrent
#print axioms KAWA.Yau.RepresentsCurrent
assert_no_sorry KAWA.Yau.HasGlobalPotential
#print axioms KAWA.Yau.HasGlobalPotential
