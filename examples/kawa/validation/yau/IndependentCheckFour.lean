module

import KAWAYau

import Mathlib.Util.AssertNoSorry

open KAWA KAWA.Yau KAWA.Mass
open DifferentialGeometry MeasureTheory Set Filter
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
attribute [local instance] realEuclideanModel_manifold
section
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {p b q r : ↥(closedForms n X)}
local notation "Sm" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

example (hp : IsKahler p) (u : Sm) (hq : IsKahler (b + ddC n X u))
    {x : X} (hx : IsLocalMax (⇑u) x) :
    relativeDet hp (b + ddC n X u) x ≤ relativeDet hp b x :=
  density_le_at_max hp u hq hx

example (hp : IsKahler p) (x : X) : relativeDet hp p x = 1 := self_density hp x

example (hp : IsKahler p) (hq : IsKahler q) (hc : classOf n X q = classOf n X p)
    {s : Set X} (hs : IsClopen s) (hne : s.Nonempty)
    {a : ℝ} (he : ∀ x ∈ s, relativeDet hp q x = a) : a = 1 :=
  multiplier_on_clopen hp hq hc hs hne he

example (hp : IsKahler p) {s : Set X} (hs : IsClopen s) (hs₁ : s.Nonempty)
    (hs₂ : sᶜ.Nonempty) :
    ∃ ρ : Sm, (∀ x, 0 < ρ x) ∧
      ¬ ∃ (q : ↥(closedForms n X)) (c : ℝ), IsKahler q ∧
      classOf n X q = classOf n X p ∧ 0 < c ∧ ∀ x, relativeDet hp q x = c * ρ x :=
  incompatible_density hp hs hs₁ hs₂

example [Nonempty X] (hp : IsKahler p) :
    ∃ (b : ↥(closedForms n (X ⊕ X))) (hb : IsKahler b)
      (ρ : C^∞⟮𝓘(ℝ, Fin n → ℂ), X ⊕ X; 𝓘(ℝ, ℝ), ℝ⟯), (∀ x, 0 < ρ x) ∧
      ¬ ∃ (q : ↥(closedForms n (X ⊕ X))) (k : ℝ), IsKahler q ∧
      classOf n (X ⊕ X) q = classOf n (X ⊕ X) b ∧ 0 < k ∧
      ∀ x, relativeDet hb q x = k * ρ x :=
  disjoint_density_counterexample hp

example (hp : IsKahler p) (hc : classOf n X q = classOf n X b) :
    (∫ x, relativeDet hp q x ∂μ(hp)) = ∫ x, relativeDet hp b x ∂μ(hp) :=
  density_mass hp hc

example [Nonempty X] (hp : IsKahler p) (ρ : X → ℝ) (hc : Continuous ρ) (hρ : ∀ x, 0 < ρ x) :
    0 < ∫ x, ρ x ∂μ(hp) :=
  mass_positive hp hc hρ

example [Nonempty X] (hp : IsKahler p) (hc : classOf n X q = classOf n X b) (ρ : Sm)
    (hρ : ∀ x, 0 < ρ x) (k : ℝ) (he : ∀ x, relativeDet hp q x = k * ρ x) :
    k = (∫ x, relativeDet hp b x ∂μ(hp)) / ∫ x, ρ x ∂μ(hp) :=
  multiplier_eq hp hc hρ he

example (hp : IsKahler p) (hq : IsKahler q) (hr : IsKahler r)
    (hc : classOf n X q = classOf n X r) (he : ∀ x, relativeDet hp q x = relativeDet hp r x) :
    q = r := metric_unique hp hq hr hc he

example [Nonempty X] (hp : IsKahler p) (ρ : Sm) (hρ : ∀ x, 0 < ρ x)
    (hq : IsKahler q) (hr : IsKahler r) (hc : classOf n X q = classOf n X b)
    (hd : classOf n X r = classOf n X b) (k l : ℝ) (he : ∀ x, relativeDet hp q x = k * ρ x)
    (hf : ∀ x, relativeDet hp r x = l * ρ x) : q = r ∧ k = l :=
  prescribed_unique hp hρ hq hr hc hd he hf

example (hp : IsKahler p) (hq : IsKahler q) (x : X) :
    volumeLogRatio (kahlerVolume q hq) (kahlerVolume p hp) x = Real.log (relativeDet hp q x) :=
  log_ratio hp hq x

example [NeZero n] (hp : IsKahler p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ↥(closedForms n X)) (hq : IsKahler q) (x : X),
      -metricTrace hp (ricciForm q hq) x / metricTrace hp q x -
      complexLaplacian hq (logMetricTrace hp hq) x ≤ C * metricTrace hq p x :=
  elliptic_log_trace hp

example [NeZero n] (hp : IsKahler p) (hq : IsKahler q) (u : Sm) (he : q = p + ddC n X u)
    (x : X) (C R : ℝ) (hl : -metricTrace hp (ricciForm q hq) x / metricTrace hp q x -
      complexLaplacian hq (logMetricTrace hp hq) x ≤ C * metricTrace hq p x)
    (hr : metricTrace hp (ricciForm q hq) x ≤ R) (hR : 0 ≤ R)
    (hx : IsLocalMax (⇑(logMetricTrace hp hq - (C + 1) • u)) x)
    (hs : 1 ≤ metricTrace hp q x) :
    metricTrace hq p x ≤ (C + 1) * (n : ℝ) + R :=
  reverse_at_max hp hq u he x hl hr hR hx hs

example [NeZero n] (hp : IsKahler p) (R D : ℝ) (hR : 0 ≤ R) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (u : Sm) (q : ↥(closedForms n X)) (hq : IsKahler q),
      q = p + ddC n X u → (∀ x, metricTrace hp (ricciForm q hq) x ≤ R) →
      (∀ x, relativeDet hp q x ≤ D) → ∀ (m : ℝ), (∀ x, m ≤ u x) →
      ∀ x, metricTrace hp q x ≤ B * Real.exp (A * (u x - m)) :=
  trace_estimate hp R D hR
end

section
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω X] [T2Space X] [CompactSpace X]
    {p a : ↥(closedForms 1 X)}
local notation "Sm" => C^∞⟮𝓘(ℝ, Fin 1 → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

example (hp : IsKahler p) (x : X) : relativeDet hp a x = metricTrace hp a x :=
  curve_relativeDet hp a x

example (hp : IsKahler p) (ha : ∀ x, 0 < metricTrace hp a x) : IsKahler a :=
  curve_kahler_of_trace hp a ha

variable [ConnectedSpace X]
example (hp : IsKahler p) (b : ↥(closedForms 1 X)) (hb : IsKahler b) (ρ : Sm)
    (hρ : ∀ x, 0 < ρ x) :
    ∃ (q : ↥(closedForms 1 X)) (k : ℝ), IsKahler q ∧ classOf 1 X q = classOf 1 X b ∧
      0 < k ∧ ∀ x, relativeDet hp q x = k * ρ x :=
  curve_prescribed hp b hb ρ hρ

example (hp : IsKahler p) (ha : IsNef 1 X (classOf 1 X a)) (hv : 0 < topPowerIntegral hp a) :
    let M := mixedPowerIntegral hp a (Finset.univ.erase (0 : Fin 1))
    let t := topPowerIntegral hp a / ((1 : ℝ) * M)
    0 < M ∧ 0 < t ∧ HasLocalRealization hp a t :=
  curve_ratio_realization hp ha hv

example (hp : IsKahler p) (ha : IsNef 1 X (classOf 1 X a)) (hv : 0 < topPowerIntegral hp a) :
    let M := mixedPowerIntegral hp a (Finset.univ.erase (0 : Fin 1))
    let t := topPowerIntegral hp a / (((1 : ℕ) : ℝ) * M)
    0 < M ∧ 0 < t ∧ HasLocalRealization hp a t :=
  ratio_realization hp ha hv (curve_prescribed hp)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel 1) X (realMetric h)

example (hp : IsKahler p) (b : ↥(closedForms 1 X)) (hb : IsKahler b)
    (ρ : Sm) (hρ : ∀ x, 0 < ρ x) :
    ∃ u : Sm, IsKahler (b + ddC 1 X u) ∧ ∀ x,
      relativeDet hp (b + ddC 1 X u) x =
      ((∫ y, relativeDet hp b y ∂μ(hp)) / ∫ y, ρ y ∂μ(hp)) * ρ x := by
  obtain ⟨q, k, hq, hc, _, he⟩ := curve_prescribed hp b hb ρ hρ
  have hk := multiplier_eq hp hc hρ he
  obtain ⟨u, hu⟩ := (class_eq_iff 1 X q b).mp hc
  exact ⟨u, hu ▸ hq, fun x ↦ by rw [← hu, he, hk]⟩
end
assert_no_sorry KAWA.Yau.density_le_at_max
#print axioms KAWA.Yau.density_le_at_max
assert_no_sorry KAWA.Yau.self_density
#print axioms KAWA.Yau.self_density
assert_no_sorry KAWA.Yau.multiplier_on_clopen
#print axioms KAWA.Yau.multiplier_on_clopen
assert_no_sorry KAWA.Yau.incompatible_density
#print axioms KAWA.Yau.incompatible_density
assert_no_sorry KAWA.Yau.disjoint_density_counterexample
#print axioms KAWA.Yau.disjoint_density_counterexample
assert_no_sorry KAWA.Yau.density_mass
#print axioms KAWA.Yau.density_mass
assert_no_sorry KAWA.Yau.mass_positive
#print axioms KAWA.Yau.mass_positive
assert_no_sorry KAWA.Yau.multiplier_eq
#print axioms KAWA.Yau.multiplier_eq
assert_no_sorry KAWA.Yau.metric_unique
#print axioms KAWA.Yau.metric_unique
assert_no_sorry KAWA.Yau.prescribed_unique
#print axioms KAWA.Yau.prescribed_unique
assert_no_sorry KAWA.Yau.log_ratio
#print axioms KAWA.Yau.log_ratio
assert_no_sorry KAWA.Yau.elliptic_log_trace
#print axioms KAWA.Yau.elliptic_log_trace
assert_no_sorry KAWA.Yau.reverse_at_max
#print axioms KAWA.Yau.reverse_at_max
assert_no_sorry KAWA.Yau.trace_estimate
#print axioms KAWA.Yau.trace_estimate
assert_no_sorry KAWA.Yau.curve_relativeDet
#print axioms KAWA.Yau.curve_relativeDet
assert_no_sorry KAWA.Yau.curve_kahler_of_trace
#print axioms KAWA.Yau.curve_kahler_of_trace
assert_no_sorry KAWA.Yau.curve_prescribed
#print axioms KAWA.Yau.curve_prescribed
assert_no_sorry KAWA.Yau.curve_ratio_realization
#print axioms KAWA.Yau.curve_ratio_realization
