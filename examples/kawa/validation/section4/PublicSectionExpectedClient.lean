module

import KAWASection4

import Mathlib.Util.AssertNoSorry

/-! # Expected-type calls through the single §4 entry point -/

noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ} {a : H11 n X}
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open TopologicalSpace GromovHausdorff Metric

example (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T)) :
    letI := moduleTopology ℝ (H11 n X)
    let c := classOf n X b - (2 * Real.pi * T) • firstChernClass b hb
    Tendsto (fun t ↦ classOf n X (w t)) (𝓝[<] T) (𝓝 c) ∧
    IsNef n X c ∧ c ∉ kahlerCone n X ∧ c ∈ frontier (kahlerCone n X : Set (H11 n X)) :=
  finite_class_boundary hb hw

assert_no_sorry KAWA.finite_class_boundary
#print axioms KAWA.finite_class_boundary

example (hb : IsKahler b) (hn : IsNef n X a) (hk : a ∉ kahlerCone n X) :
    letI := moduleTopology ℝ (H11 n X)
    (∃ p : ↥(closedForms n X), IsKahler p ∧
      ∃ (T : ℝ) (w : ℝ → ↥(closedForms n X)), 0 < T ∧ IsForwardMaximal p w (ENNReal.ofReal T) ∧
        Tendsto (fun t ↦ classOf n X (w t)) (𝓝[<] T) (𝓝 a)) ↔
      ∃ r : ℝ, 0 < r ∧ a + r • firstChernClass b hb ∈ kahlerCone n X :=
  KAWA.proposition_4_1 hb hn hk

assert_no_sorry KAWA.proposition_4_1
#print axioms KAWA.proposition_4_1

example (hb : IsKahler b) (hn : IsNef n X a)
    (hk : a ∉ kahlerCone n X) {r : ℝ} (hr : 0 < r)
    (hp : IsKahler p) (he : classOf n X p = a + r • firstChernClass b hb) :
    letI := moduleTopology ℝ (H11 n X)
    let S := r / (2 * Real.pi)
    0 < S ∧ flowTime p = ENNReal.ofReal S ∧
      classOf n X p - (2 * Real.pi * S) • firstChernClass p hp = a ∧
      (∀ t : ℝ, classOf n X p - (2 * Real.pi * t) • firstChernClass p hp =
        (1 - 2 * Real.pi * t / r) • classOf n X p + (2 * Real.pi * t / r) • a) ∧
      (∀ t : ℝ, 0 ≤ t → (classOf n X p - (2 * Real.pi * t) • firstChernClass p hp ∈
        kahlerCone n X ↔ t < S)) ∧
      ∃ w, IsForwardMaximal p w (ENNReal.ofReal S) ∧ w 0 = p ∧
        (∀ t ∈ Ico 0 S, classOf n X (w t) = a + (r - 2 * Real.pi * t) • firstChernClass b hb) ∧
        Tendsto (fun t ↦ classOf n X (w t)) (𝓝[<] S) (𝓝 a) :=
  KAWA.flow_of_positive_shift hb hn hk hr hp he

assert_no_sorry KAWA.flow_of_positive_shift
#print axioms KAWA.flow_of_positive_shift

example (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T)) :
    let α := b - T • ricciForm b hb
    let c := classOf n X b - (2 * Real.pi * T) • firstChernClass b hb
    let N := ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hb w t
    classOf n X α = c ∧ IsNef n X c ∧ c ∉ kahlerCone n X ∧
      Tendsto (flowVol hb w) (𝓝[<] T) (𝓝 (topPowerIntegral hb α / (n.factorial : ℝ))) ∧
      (N ↔ 0 < topPowerIntegral hb α) ∧ (N ↔ IsNefAndBig hb c) ∧
      (¬ N ↔ topPowerIntegral hb α = 0) ∧
      (∀ q : ↥(closedForms n X), classOf n X q = c →
        topPowerIntegral hb q = topPowerIntegral hb α) :=
  KAWA.noncollapse_at_finite_time hb hw

assert_no_sorry KAWA.noncollapse_at_finite_time
#print axioms KAWA.noncollapse_at_finite_time

example (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T)) :
    let hf := hw.2.1 T (ENNReal.ofReal_pos.mp hw.1) le_rfl
    (singularitySet w T).Nonempty ∧
      limsup (fun t : ℝ ↦ ⨆ ht : t ∈ Ico 0 T, ⨆ x : X,
        (scalarCurvature (w t) (hf.2.2.choose t ht) x : EReal)) (𝓝[<] T) = ⊤ :=
  KAWA.corollary_4_8 hb hw

assert_no_sorry KAWA.corollary_4_8
#print axioms KAWA.corollary_4_8

example (hb : IsKahler b) (ht : 0 < T) :
    let α := b - T • ricciForm b hb
    let B := fun t : ℝ ↦ T⁻¹ • ((T - t) • b + t • α)
    let Ω := kahlerVolume b hb
    IsKahlerRicciFlow b w T ↔
      ∃ φ : ℝ → C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯,
        SmoothScalarFamily (n := n) (fun q : X × ℝ ↦ φ q.2 q.1) T ∧ φ 0 = 0 ∧
        ∀ t ∈ Ico 0 T, w t = B t + ddC n X (φ t) ∧ IsKahler (B t + ddC n X (φ t)) ∧
          ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (B t + ddC n X (φ t)) Ω x) (Ico 0 T) t :=
  KAWA.finite_scalar_equivalence hb ht

assert_no_sorry KAWA.finite_scalar_equivalence
#print axioms KAWA.finite_scalar_equivalence

example (hb : IsKahler b) (hw : IsKahlerRicciFlow b w T)
    (ht : 0 < T) (U : Opens X) [Nonempty U] :
    (∃ g : ↥(closedForms n U), OpenDomain.IsKahler g ∧ SmoothTerminalOn U w T g) ↔
      (U : Set X) ⊆ (singularitySet w T)ᶜ :=
  KAWA.smooth_limit_iff_regular hb hw ht U

assert_no_sorry KAWA.smooth_limit_iff_regular
#print axioms KAWA.smooth_limit_iff_regular

example (Λ : AddSubgroup ℂ) [DiscreteTopology Λ] [CompactSpace (ℂ ⧸ Λ)] :
    letI := moduleTopology ℝ (H11 1 (ℂ ⧸ Λ))
    (∃ b : ↥(closedForms 1 (ℂ ⧸ Λ)), IsKahler b) ∧
    IsNef 1 (ℂ ⧸ Λ) 0 ∧ (0 : H11 1 (ℂ ⧸ Λ)) ∉ kahlerCone 1 (ℂ ⧸ Λ) ∧
    ¬ ∃ p : ↥(closedForms 1 (ℂ ⧸ Λ)), IsKahler p ∧
      ∃ (T : ℝ) (w : ℝ → ↥(closedForms 1 (ℂ ⧸ Λ))), 0 < T ∧
        IsForwardMaximal p w (ENNReal.ofReal T) ∧
        Tendsto (fun t ↦ classOf 1 (ℂ ⧸ Λ) (w t)) (𝓝[<] T) (𝓝 0) :=
  KAWA.torus_unrealizable Λ

assert_no_sorry KAWA.torus_unrealizable
#print axioms KAWA.torus_unrealizable

example {ι : Type*} (l : Filter ι) (X : ι → Type*)
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)] :
    Tendsto (fun i ↦ diam (Set.univ : Set (X i))) l (𝓝 0) ↔
      Tendsto (fun i ↦ toGHSpace (X i)) l (𝓝 (toGHSpace Unit)) :=
  KAWA.extinction_iff_GH l X

assert_no_sorry KAWA.extinction_iff_GH
#print axioms KAWA.extinction_iff_GH

end KAWA

namespace KAWA.Ruled
open Set Filter Blowup
open scoped Topology ENNReal
open scoped ComplexOrder
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example (p : ↥(closedForms 2 Surface)) (hp : IsKahler p)
    (h : classOf 2 Surface p = (4 : ℝ) • a - b) :
    letI := moduleTopology ℝ (H11 2 Surface)
    let T := 1 / (2 * Real.pi)
    let q := Plane.blowdownForm ((2 * Real.pi)⁻¹ • Plane.fubiniStudy)
    classOf 2 Surface q = a ∧
    a = (2 * Real.pi)⁻¹ • Plane.blowdownClass (classOf 2 Plane.Space Plane.fubiniStudy) ∧
    (∀ (f : Chart 2 Surface) z, z ∈ f.val.target → (metricMatrix q f z).PosSemidef) ∧
    surfaceNullLocus q = range exceptional ∧
    (∀ x : Surface, x ∈ range exceptional ↔
      ∃ A : Set Surface, IsIrreducibleAnalyticSubvariety (Fin 2 → ℂ) A ∧ A.Infinite ∧
        regularMass q A = 0 ∧ x ∈ A) ∧
    0 < T ∧ flowTime p = ENNReal.ofReal T ∧
    classOf 2 Surface (p - T • ricciForm p hp) = a ∧
    period false (p - T • ricciForm p hp) = 0 ∧
    topPowerIntegral hp (p - T • ricciForm p hp) = 1 ∧
    IsNefAndBig hp a ∧ a ∉ kahlerCone 2 Surface ∧
    ∃ w, IsForwardMaximal p w (ENNReal.ofReal T) ∧
      Tendsto (fun t ↦ classOf 2 Surface (w t)) (𝓝[<] T) (𝓝 a) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hp w t) ∧
      (∀ t ∈ Ico 0 T, period false (w t) = 1 - 2 * Real.pi * t) ∧
      Tendsto (fun t ↦ period false (w t)) (𝓝[<] T) (𝓝 0) ∧
      Tendsto (flowVol hp w) (𝓝[<] T) (𝓝 (1/2)) ∧
      (singularitySet w T).Nonempty ∧
      singularitySet w T = surfaceNullLocus q ∧
      IsIrreducibleAnalyticSubvariety (Fin 2 → ℂ) (singularitySet w T) ∧
      (∃ g : ↥(closedForms 2 offExceptional), OpenDomain.IsKahler g ∧
        SmoothTerminalOn offExceptional w T g) ∧
      (∃ r : ℝ, 0 < r ∧ a + r • firstChernClass p hp = classOf 2 Surface p ∧
        T = r / (2 * Real.pi)) :=
  KAWA.Ruled.example_4_2 p hp h

assert_no_sorry KAWA.Ruled.example_4_2
#print axioms KAWA.Ruled.example_4_2

example :
    let T := 1 / (4 * Real.pi)
    ∃ (p : ↥(closedForms 2 Surface)) (hp : IsKahler p) (w : ℝ → ↥(closedForms 2 Surface)),
      classOf 2 Surface p = (2 : ℝ) • a - b ∧
      0 < T ∧ flowTime p = ENNReal.ofReal T ∧ IsForwardMaximal p w (ENNReal.ofReal T) ∧
      Tendsto (flowVol hp w) (𝓝[<] T) (𝓝 0) ∧
      ¬ (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hp w t) ∧
      topPowerIntegral hp (p - T • ricciForm p hp) = 0 ∧
      0 < topPowerIntegral hp (p - (2 * Real.pi * T) • ricciForm p hp) :=
  KAWA.Ruled.printed_volume_counterexample

assert_no_sorry KAWA.Ruled.printed_volume_counterexample
#print axioms KAWA.Ruled.printed_volume_counterexample

example {p : ↥(closedForms 2 Surface)} {T r : ℝ}
    {w : ℝ → ↥(closedForms 2 Surface)} (hp : IsKahler p) (ht : 0 < T)
    (hc : classOf 2 Surface p - (2 * Real.pi * T) • firstChernClass p hp = r • a)
    (hr : 0 < r) (hw : IsKahlerRicciFlow p w T) :
    (∃ g : ↥(closedForms 2 offExceptional), OpenDomain.IsKahler g ∧
      SmoothTerminalOn offExceptional w T g) ∧ singularitySet w T ⊆ range exceptional :=
  KAWA.Ruled.smooth_off_exceptional hp ht hc hr hw

assert_no_sorry KAWA.Ruled.smooth_off_exceptional
#print axioms KAWA.Ruled.smooth_off_exceptional

example :
    classOf 2 Surface ((2 * Real.pi)⁻¹ • ambientForm) = a ∧
    surfaceNullLocus ((2 * Real.pi)⁻¹ • ambientForm) = range exceptional ∧
    ∀ x : Surface, x ∈ range exceptional ↔
      ∃ A : Set Surface, IsIrreducibleAnalyticSubvariety (Fin 2 → ℂ) A ∧ A.Nontrivial ∧ x ∈ A ∧
        ∀ q : ↥(closedForms 2 Surface), classOf 2 Surface q = a →
          (∀ (f : Chart 2 Surface) z, z ∈ f.val.target → (metricMatrix q f z).PosSemidef) →
          regularMass q A = 0 :=
  KAWA.Ruled.null_a

assert_no_sorry KAWA.Ruled.null_a
#print axioms KAWA.Ruled.null_a

end KAWA.Ruled
