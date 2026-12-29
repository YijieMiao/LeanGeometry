module
import KAWASection4
import Mathlib.Util.AssertNoSorry
noncomputable section
namespace Independent.SectionAmbientClass
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open KAWA.Ruled
open scoped ComplexOrder
example (q : ↥(closedForms 2 Surface))
    (hq : ∀ (f : Chart 2 Surface) z, z ∈ f.val.target → (metricMatrix q f z).PosSemidef)
    (hc : classOf 2 Surface q = Ruled.a) (p : RegularPiece (range exceptional)) :
    p.mass q = 0 :=
  (regularMass_zero_iff _).mp (exceptional_zero_mass_of_class hq hc) p
example (f : Chart 2 Surface) (z : Fin 2 → ℂ) (hz : z ∈ f.val.target) :
   (metricMatrix ((2 * Real.pi)⁻¹ • ambientForm) f z).PosSemidef :=
  normalized_ambient_semipositive f hz

assert_no_sorry KAWA.Ruled.normalized_ambient_semipositive
#print axioms KAWA.Ruled.normalized_ambient_semipositive
assert_no_sorry KAWA.Ruled.curve_coefficient_zero
#print axioms KAWA.Ruled.curve_coefficient_zero
assert_no_sorry KAWA.Ruled.exceptional_entry_zero_of_period
#print axioms KAWA.Ruled.exceptional_entry_zero_of_period
assert_no_sorry KAWA.Ruled.exceptional_zero_mass_of_period
#print axioms KAWA.Ruled.exceptional_zero_mass_of_period
assert_no_sorry KAWA.Ruled.exceptional_zero_mass_of_class
#print axioms KAWA.Ruled.exceptional_zero_mass_of_class
end Independent.SectionAmbientClass
namespace Independent.SectionBeyondTime
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T)) :
    letI := moduleTopology ℝ (H11 n X)
    classOf n X (b - (2 * Real.pi * T) • ricciForm b hb) ∉
       closure (kahlerCone n X : Set (H11 n X)) :=
  printed_class_not_nef hb hw
example (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T)) :
    ∀ t > T, ¬ IsNef n X (classOf n X (b - t • ricciForm b hb)) :=
  fun _ ht ↦ not_nef_after_time hb hw ht

assert_no_sorry KAWA.not_nef_after_time
#print axioms KAWA.not_nef_after_time
assert_no_sorry KAWA.printed_class_not_nef
#print axioms KAWA.printed_class_not_nef
end Independent.SectionBeyondTime
namespace Independent.SectionBigBarrier
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open KAWA.Ruled MeasureTheory
open scoped ComplexOrder MatrixOrder
private local instance : MeasurableSpace Surface := borel Surface
local notation "V" => (Fin 2 → ℂ)
example (p β : ↥(closedForms 2 Surface)) (hp : IsKahler p)
    (hn : IsNef 2 Surface (classOf 2 Surface β)) (ht : 0 < topPowerIntegral hp β) :
    ∃ (q : ↥(closedForms 2 Surface)) (ψ : Surface → WithBot ℝ),
      classOf 2 Surface q = classOf 2 Surface β ∧
      (∀ (f : Chart 2 Surface) z, z ∈ f.val.target → (metricMatrix q f z).PosSemidef) ∧
      (surfaceNullLocus q = ∅ ∨ surfaceNullLocus q = range exceptional) ∧
      UpperSemicontinuous ψ ∧ (∀ x, ψ x ≤ 0) ∧
      (∀ Θ : PositiveVolume 2 Surface,
        Integrable (fun x ↦ (ψ x).unbotD 0) (positiveVolumeMeasure hp Θ) ∧
        ∀ᵐ x ∂positiveVolumeMeasure hp Θ, ψ x ≠ ⊥) ∧
      (∀ x, ψ x = ⊥ ↔ x ∈ surfaceNullLocus q) ∧
      (∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
        ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ (e : Chart 2 Surface) z, z ∈ e.val.target →
        e.val.symm z ∉ surfaceNullLocus q →
        ε • metricMatrix p e z ≤ metricMatrix β e z +
          leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z) :=
  blowup_barrier hp hn ht
example (p : ↥(closedForms 2 Surface)) (hp : IsKahler p) : surfaceNullLocus p = ∅ :=
  kahler_null_empty hp

assert_no_sorry KAWA.Ruled.kahler_null_empty
#print axioms KAWA.Ruled.kahler_null_empty
assert_no_sorry KAWA.Ruled.blowup_barrier
#print axioms KAWA.Ruled.blowup_barrier
assert_no_sorry KAWA.Ruled.nef_big_boundary_ray
#print axioms KAWA.Ruled.nef_big_boundary_ray
end Independent.SectionBigBarrier
namespace Independent.SectionBlowdownLimit
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open KAWA.Ruled
example {q : ↥(closedForms 2 Surface)} {v : ℝ → ↥(closedForms 2 Surface)}
    (hq : IsKahler q) (hc : classOf 2 Surface q = (4 : ℝ) • Ruled.a - Ruled.b)
    (hv : IsForwardMaximal q v (ENNReal.ofReal (1 / (2 * Real.pi)))) :
    (∃ g : ↥(closedForms 2 offExceptional), OpenDomain.IsKahler g ∧
      SmoothTerminalOn offExceptional v (1/(2 * Real.pi)) g) ∧
    ∀ x ∈ singularitySet v (1/(2 * Real.pi)), ∃ y, exceptional y = x :=
  ⟨(example_4_2_local hq hc hv).1,fun _ hx ↦ (example_4_2_local hq hc hv).2 hx⟩

assert_no_sorry KAWA.background_for_representative
#print axioms KAWA.background_for_representative
assert_no_sorry KAWA.Ruled.exceptional_barrier
#print axioms KAWA.Ruled.exceptional_barrier
assert_no_sorry KAWA.Ruled.offExceptional
#print axioms KAWA.Ruled.offExceptional
assert_no_sorry KAWA.Ruled.offExceptional_nonempty
#print axioms KAWA.Ruled.offExceptional_nonempty
assert_no_sorry KAWA.Ruled.inhabitedComplement
#print axioms KAWA.Ruled.inhabitedComplement
assert_no_sorry KAWA.Ruled.smooth_off_exceptional
#print axioms KAWA.Ruled.smooth_off_exceptional
assert_no_sorry KAWA.Ruled.example_4_2_local
#print axioms KAWA.Ruled.example_4_2_local
end Independent.SectionBlowdownLimit
namespace Independent.SectionBlowup
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open KAWA.Ruled
example :
    letI := moduleTopology ℝ (H11 2 Surface)
    let S := 1 / (2 * Real.pi)
    ∃ (q : ↥(closedForms 2 Surface)) (hq : IsKahler q),
      classOf 2 Surface q = (4 : ℝ) • Ruled.a - Ruled.b ∧
      flowTime q = ENNReal.ofReal S ∧
      classOf 2 Surface (q - S • ricciForm q hq) = Ruled.a ∧
      period false (q - S • ricciForm q hq) = 0 ∧
      topPowerIntegral hq (q - S • ricciForm q hq) = 1 ∧
      IsNefAndBig hq Ruled.a ∧ Ruled.a ∉ kahlerCone 2 Surface ∧
      ∃ v, IsForwardMaximal q v (ENNReal.ofReal S) ∧
        Tendsto (fun t ↦ classOf 2 Surface (v t)) (𝓝[<] S) (𝓝 Ruled.a) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 S, C⁻¹ ≤ flowVol hq v t) ∧
        (∀ t ∈ Ico 0 S, period false (v t) = 1 - 2 * Real.pi * t) ∧
        Tendsto (fun t ↦ period false (v t)) (𝓝[<] S) (𝓝 0) ∧
        Tendsto (flowVol hq v) (𝓝[<] S) (𝓝 (1/2)) ∧
        (singularitySet v S).Nonempty ∧
        (∃ r : ℝ, 0 < r ∧ Ruled.a + r • firstChernClass q hq = classOf 2 Surface q ∧
          S = r / (2 * Real.pi)) := by
  obtain ⟨q,hq,h⟩ := example_4_2_initial
  exact ⟨q,hq,h,(example_4_2_flow q hq h).2⟩

assert_no_sorry KAWA.Ruled.example_4_2_initial
#print axioms KAWA.Ruled.example_4_2_initial
assert_no_sorry KAWA.Ruled.example_4_2_flow
#print axioms KAWA.Ruled.example_4_2_flow
assert_no_sorry KAWA.Ruled.duality
#print axioms KAWA.Ruled.duality
assert_no_sorry KAWA.Ruled.period
#print axioms KAWA.Ruled.period
assert_no_sorry KAWA.Ruled.Surface
#print axioms KAWA.Ruled.Surface
assert_no_sorry KAWA.Ruled.a
#print axioms KAWA.Ruled.a
assert_no_sorry KAWA.Ruled.b
#print axioms KAWA.Ruled.b
end Independent.SectionBlowup
namespace Independent.SectionBoundedEquivalence
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example :
    (∀ (p : ↥(closedForms n X)) (hp : IsKahler p) (S : ℝ), 0 < S →
      flowTime p = ENNReal.ofReal S →
      ∀ Ω : PositiveVolume n X, ricciVolume Ω = ricciForm p hp →
      ∀ φ : ℝ → RealFn, SmoothScalarFamily (n := n) (fun x : X × ℝ ↦ φ x.2 x.1) S →
        φ 0 = 0 →
        (∀ t ∈ Ico 0 S,
          let bg := S⁻¹ • ((S - t) • p + t • (p - S • ricciForm p hp))
          IsKahler (bg + ddC n X (φ t)) ∧ ∀ x : X, HasDerivWithinAt (fun u ↦ φ u x)
            (kahlerLog (bg + ddC n X (φ t)) Ω x) (Ico 0 S) t) →
        ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Ico 0 S, ∀ x : X, -M ≤ φ t x)
    ↔
    (∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (α : ↥(closedForms n X)),
      IsNef n X (classOf n X α) →
      (∃ r : ℝ, 0 < r ∧ classOf n X α + r • firstChernClass b hb ∈ kahlerCone n X) →
      ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε → ∃ η : RealFn,
        (∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : Fin n → ℂ,
          -ε * b.val e z ![v, Complex.I • v] ≤
            (α + ddC n X η).val e z ![v, Complex.I • v]) ∧
        (⨆ x : X, |η x|) ≤ M) :=
  proposition_4_14_maximal (n := n) (X := X)

example (hb : IsKahler b) (hT : 0 < T) (hw : IsKahlerRicciFlow b w T) :
    ScalarPotentialLower b hb T ↔ HasBoundedPotential b (b - T • ricciForm b hb) :=
  scalarPotentialLower_iff_endpoint hb hT hw

assert_no_sorry KAWA.ScalarPotentialLower
#print axioms KAWA.ScalarPotentialLower
assert_no_sorry KAWA.HasBoundedPotential
#print axioms KAWA.HasBoundedPotential
assert_no_sorry KAWA.hasBoundedPotential_iff
#print axioms KAWA.hasBoundedPotential_iff
assert_no_sorry KAWA.hasBoundedPotential_congr
#print axioms KAWA.hasBoundedPotential_congr
assert_no_sorry KAWA.scalarPotentialLower_iff_endpoint
#print axioms KAWA.scalarPotentialLower_iff_endpoint
assert_no_sorry KAWA.bounded_potential_of_maximal_estimate
#print axioms KAWA.bounded_potential_of_maximal_estimate
assert_no_sorry KAWA.scalar_estimate_of_bounded_potentials
#print axioms KAWA.scalar_estimate_of_bounded_potentials
assert_no_sorry KAWA.proposition_4_14
#print axioms KAWA.proposition_4_14
assert_no_sorry KAWA.proposition_4_14_maximal
#print axioms KAWA.proposition_4_14_maximal
assert_no_sorry KAWA.proposition_4_14_universal
#print axioms KAWA.proposition_4_14_universal
end Independent.SectionBoundedEquivalence
namespace Independent.SectionBoundedScalar
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example (hb : IsKahler b) (hT : 0 < T) (Ω : PositiveVolume n X)
    (hΩ : ricciVolume Ω = ricciForm b hb) :
    let α := b - T • ricciForm b hb
    let bg := fun t : ℝ ↦ T⁻¹ • ((T - t) • b + t • α)
    IsKahlerRicciFlow b w T ↔
      ∃ φ : ℝ → RealFn, SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        φ 0 = 0 ∧ ∀ t ∈ Ico 0 T,
        w t = bg t + ddC n X (φ t) ∧ IsKahler (bg t + ddC n X (φ t)) ∧
        ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
          (kahlerLog (bg t + ddC n X (φ t)) Ω x) (Ico 0 T) t :=
  finite_flow_iff_interpolated_scalar hb hT Ω hΩ

assert_no_sorry KAWA.finite_flow_iff_affine_scalar
#print axioms KAWA.finite_flow_iff_affine_scalar
assert_no_sorry KAWA.finite_flow_iff_interpolated_scalar
#print axioms KAWA.finite_flow_iff_interpolated_scalar
end Independent.SectionBoundedScalar
namespace Independent.SectionCollapse
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T))
    (hcollapse : ¬ ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hb w t) :
    let c := classOf n X b - (2 * Real.pi * T) • firstChernClass b hb
    IsNef n X c ∧ ¬ IsNefAndBig hb c ∧
      (∀ α : ↥(closedForms n X), classOf n X α = c → topPowerIntegral hb α = 0) ∧
      Tendsto (flowVol hb w) (𝓝[<] T) (𝓝 0) ∧ singularitySet w T = univ :=
  collapsed_finite_time hb hw hcollapse

example (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T)) :
    (¬ ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hb w t) ↔
      Tendsto (flowVol hb w) (𝓝[<] T) (𝓝 0) :=
  collapsed_iff_volume_tendsto_zero hb hw
assert_no_sorry KAWA.collapsed_iff_volume_tendsto_zero
#print axioms KAWA.collapsed_iff_volume_tendsto_zero
assert_no_sorry KAWA.volume_lower_of_local_scalar_upper
#print axioms KAWA.volume_lower_of_local_scalar_upper
assert_no_sorry KAWA.collapsed_scalar_unbounded_near
#print axioms KAWA.collapsed_scalar_unbounded_near
assert_no_sorry KAWA.singularitySet_eq_univ_of_collapse
#print axioms KAWA.singularitySet_eq_univ_of_collapse
assert_no_sorry KAWA.collapsed_finite_time
#print axioms KAWA.collapsed_finite_time
end Independent.SectionCollapse
namespace Independent.SectionCollapsePotential
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y] [T2Space Y] [CompactSpace Y]
  (g : C^ω⟮𝓘(ℂ, Fin n → ℂ), X; 𝓘(ℂ, Fin m → ℂ), Y⟯) {q : ↥(closedForms m Y)}
example [Nonempty X] (hd : m < n) (hb : IsKahler b) (hq : IsKahler q) (hr : 0 < r)
    (h : classOf n X b = r • firstChernClass b hb + holomorphicPullClass g (classOf m Y q)) :
    let S := r / (2 * Real.pi)
    flowTime b = ENNReal.ofReal S ∧
    topPowerIntegral hb (holomorphicPull g q) = 0 ∧
    ScalarPotentialLower b hb S ∧
    ∃ v, IsForwardMaximal b v (ENNReal.ofReal S) ∧
      Tendsto (flowVol hb v) (𝓝[<] S) (𝓝 0) ∧ singularitySet v S = univ ∧
      (letI := moduleTopology ℝ (H11 n X)
       Tendsto (fun t ↦ classOf n X (v t)) (𝓝[<] S) (𝓝 (classOf n X (holomorphicPull g q)))) := by
  obtain ⟨_,hS,_,_,_,_,hZ,⟨v,hv⟩,hmax⟩ := collapse_of_fibration_class g hd hb hq hr h
  obtain ⟨_,hc,_,hV,hSing⟩ := hmax v hv
  rw [holomorphicPullClass_apply] at hc
  exact ⟨hS,hZ,(fibration_scalar_lower g hd hb hq hr h).2,v,hv,hV,hSing,hc⟩

assert_no_sorry KAWA.holomorphicPull
#print axioms KAWA.holomorphicPull
assert_no_sorry KAWA.holomorphicPull_eval
#print axioms KAWA.holomorphicPull_eval
assert_no_sorry KAWA.metricMatrix_holomorphicPull
#print axioms KAWA.metricMatrix_holomorphicPull
assert_no_sorry KAWA.holomorphicPull_ddC
#print axioms KAWA.holomorphicPull_ddC
assert_no_sorry KAWA.holomorphicPullClass
#print axioms KAWA.holomorphicPullClass
assert_no_sorry KAWA.holomorphicPullClass_apply
#print axioms KAWA.holomorphicPullClass_apply
assert_no_sorry KAWA.nef_and_zero_of_local_pullback
#print axioms KAWA.nef_and_zero_of_local_pullback
assert_no_sorry KAWA.collapse_of_local_pullback
#print axioms KAWA.collapse_of_local_pullback
assert_no_sorry KAWA.collapse_of_fibration_class
#print axioms KAWA.collapse_of_fibration_class
assert_no_sorry KAWA.bounded_potential_of_holomorphic_pull
#print axioms KAWA.bounded_potential_of_holomorphic_pull
assert_no_sorry KAWA.fibration_scalar_lower
#print axioms KAWA.fibration_scalar_lower
end Independent.SectionCollapsePotential
namespace Independent.SectionCorrection
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T)) :
    letI := moduleTopology ℝ (H11 n X)
    let bad := b - (2 * Real.pi * T) • ricciForm b hb
    classOf n X bad ≠ classOf n X b - (2 * Real.pi * T) • firstChernClass b hb ∧
      ¬ Tendsto (fun t ↦ classOf n X (w t)) (𝓝[<] T) (𝓝 (classOf n X bad)) ∧
      ¬ ∃ Ω : PositiveVolume n X, ricciVolume Ω = -(T⁻¹ • (bad - b)) :=
  printed_endpoint_not_limit hb hw

assert_no_sorry KAWA.printed_endpoint_not_limit
#print axioms KAWA.printed_endpoint_not_limit
end Independent.SectionCorrection
namespace Independent.SectionEndpoint
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T)) :
    letI := moduleTopology ℝ (H11 n X)
    let α := classOf n X b - (2 * Real.pi * T) • firstChernClass b hb
    Tendsto (fun t ↦ classOf n X (w t)) (𝓝[<] T) (𝓝 α) ∧
      α ∈ closure (kahlerCone n X : Set (H11 n X)) ∧
      α ∉ kahlerCone n X ∧ α ∈ frontier (kahlerCone n X : Set (H11 n X)) :=
  finite_class_boundary hb hw

example (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T)) :
    letI := moduleTopology ℝ (H11 n X)
    Tendsto (fun t ↦ classOf n X (w t)) (𝓝[<] T) (𝓝 a) ↔
      classOf n X b - (2 * Real.pi * T) • firstChernClass b hb = a :=
  finite_class_limit_iff hb hw

example (hb : IsKahler b) (hn : IsNef n X a) (hk : a ∉ kahlerCone n X)
    (hr : 0 < r) (hp : IsKahler p) (he : classOf n X p = a + r • firstChernClass b hb) :
    let T₀ := r / (2 * Real.pi)
    flowTime p = ENNReal.ofReal T₀ ∧
      classOf n X p - (2 * Real.pi * T₀) • firstChernClass p hp = a :=
  shifted_lifespan hb hn hk hr hp he

example (hb : IsKahler b) (hn : IsNef n X a) (hk : a ∉ kahlerCone n X)
    (hr : 0 < r) (he : a + r • firstChernClass b hb ∈ kahlerCone n X) :
    ∃ (p : ↥(closedForms n X)) (hp : IsKahler p) (T : ℝ) (w : ℝ → ↥(closedForms n X)),
      0 < T ∧ IsForwardMaximal p w (ENNReal.ofReal T) ∧
      classOf n X p - (2 * Real.pi * T) • firstChernClass p hp = a :=
  realize_finite_endpoint hb hn hk ⟨r, hr, he⟩

assert_no_sorry KAWA.finite_endpoint
#print axioms KAWA.finite_endpoint
assert_no_sorry KAWA.tendsto_finite_class
#print axioms KAWA.tendsto_finite_class
assert_no_sorry KAWA.finite_class_limit_iff
#print axioms KAWA.finite_class_limit_iff
assert_no_sorry KAWA.finite_class_boundary
#print axioms KAWA.finite_class_boundary
assert_no_sorry KAWA.shifted_lifespan
#print axioms KAWA.shifted_lifespan
assert_no_sorry KAWA.realize_finite_endpoint
#print axioms KAWA.realize_finite_endpoint
assert_no_sorry KAWA.flowTime_eq_classTime
#print axioms KAWA.flowTime_eq_classTime
end Independent.SectionEndpoint
namespace Independent.SectionEquation
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example (hb : IsKahler b) (hT : 0 < T) :
    let q := b - T • ricciForm b hb
    let B := fun t : ℝ ↦ T⁻¹ • ((T - t) • b + t • q)
    IsKahlerRicciFlow b w T ↔
      ∃ φ : ℝ → RealFn,
        SmoothScalarFamily (n := n) (fun v : X × ℝ ↦ φ v.2 v.1) T ∧ φ 0 = 0 ∧
        ∀ t ∈ Ico 0 T, w t = B t + ddC n X (φ t) ∧ IsKahler (B t + ddC n X (φ t)) ∧
          ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (B t + ddC n X (φ t)) (kahlerVolume b hb) x) (Ico 0 T) t :=
  finite_scalar_equivalence hb hT
example (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T)) (t : ℝ)
    (h : t ∈ Ioo 0 T) :
    classOf n X (T⁻¹ • ((T - t) • b + t • (b - (2 * Real.pi * T) • ricciForm b hb))) ≠
      classOf n X (w t) :=
  fun he ↦ h.1.ne' ((printed_background_class hb hw t ⟨h.1.le,h.2⟩).mp he)

assert_no_sorry KAWA.finite_scalar_equivalence
#print axioms KAWA.finite_scalar_equivalence
assert_no_sorry KAWA.printed_background_class
#print axioms KAWA.printed_background_class
end Independent.SectionEquation
namespace Independent.SectionExample
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open KAWA.Ruled
local notation "V" => (Fin 2 → ℂ)
local notation "Q" => Plane.blowdownForm ((2 * Real.pi)⁻¹ • Plane.fubiniStudy)
example (e : Chart 2 Surface) (f : Chart 2 Plane.Space) (z u v : V)
    (hx : Ruled.blowdown (e.val.symm z) ∈ f.val.source) :
    (Q).val e z ![u,v] =
       ((2 * Real.pi)⁻¹ • Plane.fubiniStudy).val f (f.val (Ruled.blowdown (e.val.symm z)))
       ![fderiv ℂ (f.val ∘ Ruled.blowdown ∘ e.val.symm) z u,
         fderiv ℂ (f.val ∘ Ruled.blowdown ∘ e.val.symm) z v] :=
  Plane.blowdownForm_eval _ e f z hx u v
example :
    letI := moduleTopology ℝ (H11 2 Surface)
    let S := 1/(2 * Real.pi)
    ∃ (q : ↥(closedForms 2 Surface)) (hq : IsKahler q) (v : ℝ → ↥(closedForms 2 Surface)),
      classOf 2 Surface q = (4 : ℝ) • Ruled.a - Ruled.b ∧
      flowTime q = ENNReal.ofReal S ∧ IsForwardMaximal q v (ENNReal.ofReal S) ∧
      Tendsto (fun t ↦ classOf 2 Surface (v t)) (𝓝[<] S) (𝓝 (classOf 2 Surface Q)) ∧
      Tendsto (fun t ↦ period false (v t)) (𝓝[<] S) (𝓝 0) ∧
      Tendsto (flowVol hq v) (𝓝[<] S) (𝓝 (1/2)) ∧
      singularitySet v S = surfaceNullLocus Q ∧ surfaceNullLocus Q = range exceptional ∧
      (∀ x : Surface, x ∈ range exceptional ↔
       ∃ A : Set Surface, IsIrreducibleAnalyticSubvariety V A ∧ A.Infinite ∧
        regularMass Q A = 0 ∧ x ∈ A) ∧
      ∃ g : ↥(closedForms 2 offExceptional), OpenDomain.IsKahler g ∧
        SmoothTerminalOn offExceptional v S g := by
  obtain ⟨q,hq,hclass⟩ := example_4_2_initial
  obtain ⟨hc,_,_,he,hE,_,ht,_,_,_,_,_,v,hv,hl,_,_,hz,hVol,_,hS,_,hg,_⟩ :=
    example_4_2 q hq hclass
  refine ⟨q,hq,v,hclass,ht,hv,?_,hz,hVol,hS,he,hE,hg⟩
  rwa [hc]

assert_no_sorry KAWA.Ruled.example_4_2
#print axioms KAWA.Ruled.example_4_2
assert_no_sorry KAWA.Plane.blowdownForm_eval
#print axioms KAWA.Plane.blowdownForm_eval
assert_no_sorry KAWA.Plane.blowdownClass_fubiniStudy
#print axioms KAWA.Plane.blowdownClass_fubiniStudy
assert_no_sorry KAWA.Plane.blowdownForm_fubiniStudy
#print axioms KAWA.Plane.blowdownForm_fubiniStudy
end Independent.SectionExample
namespace Independent.SectionExceptionalLimit
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open KAWA.Ruled
example :
  let S := 1/(2 * Real.pi)
  ∃ (q : ↥(closedForms 2 Surface)) (hq : IsKahler q) (v : ℝ → ↥(closedForms 2 Surface)),
   classOf 2 Surface q = (4 : ℝ) • Ruled.a - Ruled.b ∧ IsForwardMaximal q v (ENNReal.ofReal S) ∧
   Tendsto (flowVol hq v) (𝓝[<] S) (𝓝 (1/2)) ∧
   singularitySet v S = range exceptional ∧
   ∃ g : ↥(closedForms 2 offExceptional), OpenDomain.IsKahler g ∧
      SmoothTerminalOn offExceptional v S g := by
  obtain ⟨q,hq,hc⟩ := example_4_2_initial
  obtain ⟨_,_,_,_,_,_,_,v,hv,_,_,_,_,hV,_,he,hg,_⟩ := example_4_2_convergence q hq hc
  exact ⟨q,hq,v,hc,hv,hV,he,hg⟩

assert_no_sorry KAWA.Ruled.exceptional_limit
#print axioms KAWA.Ruled.exceptional_limit
assert_no_sorry KAWA.Ruled.example_4_2_convergence
#print axioms KAWA.Ruled.example_4_2_convergence
end Independent.SectionExceptionalLimit
namespace Independent.SectionExtinction
open KAWA Set Filter GromovHausdorff Metric
open scoped Topology
variable {T : ℝ} (X : ℝ → Type*) [∀ t, MetricSpace (X t)] [∀ t, CompactSpace (X t)] [∀ t, Nonempty (X t)]

example : Tendsto (fun t ↦ diam (Set.univ : Set (X t))) (𝓝[<] T) (𝓝 0) ↔
    Tendsto (fun t ↦ toGHSpace (X t)) (𝓝[<] T) (𝓝 (toGHSpace Unit)) :=
  extinction_iff_GH _ X
example (t : ℝ) : dist (toGHSpace (X t)) (toGHSpace Unit) = diam (Set.univ : Set (X t)) / 2 :=
  ghDist_point (X t)

assert_no_sorry KAWA.ghDist_point
#print axioms KAWA.ghDist_point
assert_no_sorry KAWA.extinction_iff_GH
#print axioms KAWA.extinction_iff_GH
end Independent.SectionExtinction
namespace Independent.SectionLocalCauchy
open KAWA Set Filter
open scoped Topology
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example {f : (Fin 2 → ℂ) → ℂ} {U : Set (Fin 2 → ℂ)} (ho : IsOpen U)
    (hd : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U :=
  fun _ hx ↦ analyticAt_of_differentiableOn_surface hd (ho.mem_nhds hx)

assert_no_sorry KAWA.analyticAt_of_differentiableOn_surface
#print axioms KAWA.analyticAt_of_differentiableOn_surface
end Independent.SectionLocalCauchy
namespace Independent.SectionLocalCurvature
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open TopologicalSpace
local notation "Vec" => (Fin n → ℂ)
example (hw : IsKahlerRicciFlow b w T) (hT : 0 < T)
    {U : Opens X} [Nonempty U] {q : ↥(closedForms n U)}
    (hq : ∀ e : Chart n U, ∀ z ∈ e.val.target, ∀ v : Vec, v ≠ 0 → 0 < q.val e z ![v,Complex.I • v])
    (hs : ∀ (e : Chart n U) (m : ℕ) (K : Set Vec), IsCompact K → K ⊆ e.val.target →
      TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m ((OpenDomain.restrictForm U (w t)).val e))
        (iteratedFDeriv ℝ m (q.val e)) (𝓝[<] T) K) {x : X} (hx : x ∈ U) :
    x ∉ singularitySet w T :=
  notMem_singularitySet_of_smoothTerminalOn (a := q) hw hT hq hs hx

assert_no_sorry KAWA.notMem_singularitySet_of_smoothTerminalOn
#print axioms KAWA.notMem_singularitySet_of_smoothTerminalOn
end Independent.SectionLocalCurvature
namespace Independent.SectionLocalEquation
open KAWA Set Filter
open scoped Topology
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open scoped Manifold ContDiff
local notation "V" => (Fin 2 → ℂ)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y]
  [IsManifold 𝓘(ℂ,V) ω Y] [T2Space Y] [CompactSpace Y] {A U : Set Y}
example (ha : IsIrreducibleAnalyticSubvariety V A)
    (hn : A.Infinite) (ho : IsOpen U) (hm : (A ∩ U).Nonempty) :
    ∃ (e : OpenPartialHomeomorph Y V) (x : Y), e ∈ IsManifold.maximalAtlas 𝓘(ℂ,V) ω Y ∧
      x ∈ e.source ∧ x ∈ A ∧ e.source ⊆ U ∧
      (e.source ⊆ A ∨ ∀ y ∈ e.source, y ∈ A ↔ e y 1 = 0) :=
  analytic_surface_patch ha (ha.nontrivial_iff_infinite.mpr hn) ho hm

assert_no_sorry KAWA.IsIrreducibleAnalyticSubvariety.other_point
#print axioms KAWA.IsIrreducibleAnalyticSubvariety.other_point
assert_no_sorry KAWA.IsIrreducibleAnalyticSubvariety.nontrivial_iff_infinite
#print axioms KAWA.IsIrreducibleAnalyticSubvariety.nontrivial_iff_infinite
assert_no_sorry KAWA.analytic_surface_patch
#print axioms KAWA.analytic_surface_patch
end Independent.SectionLocalEquation
namespace Independent.SectionLocalPotential
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open TopologicalSpace
local notation "Vec" => (Fin n → ℂ)
example (hb : IsKahler b) (hw : IsKahlerRicciFlow b w T)
    (hT : 0 < T) (U : Opens X) [Nonempty U]
    (hc : ∀ K : Set X, IsCompact K → K ⊆ U → ∃ A : ℝ, 0 < A ∧
      ∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ K → ∀ v : Vec,
        A⁻¹ * b.val e z ![v,Complex.I • v] ≤ (w t).val e z ![v,Complex.I • v] ∧
        (w t).val e z ![v,Complex.I • v] ≤ A * b.val e z ![v,Complex.I • v]) :
    ∃ a : ↥(closedForms n U),
      (∀ e : Chart n U, ∀ z ∈ e.val.target, ∀ v : Vec, v ≠ 0 → 0 < a.val e z ![v,Complex.I • v]) ∧
      ∀ (e : Chart n U) (m : ℕ) (K : Set Vec), IsCompact K → K ⊆ e.val.target →
        TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m ((OpenDomain.restrictForm U (w t)).val e))
          (iteratedFDeriv ℝ m (a.val e)) (𝓝[<] T) K :=
  local_metric_limit hb hw hT U hc

assert_no_sorry KAWA.log_coordinate_bound_on_open
#print axioms KAWA.log_coordinate_bound_on_open
assert_no_sorry KAWA.SmoothTerminalOn
#print axioms KAWA.SmoothTerminalOn
assert_no_sorry KAWA.local_metric_limit
#print axioms KAWA.local_metric_limit
assert_no_sorry KAWA.OpenDomain.IsKahler
#print axioms KAWA.OpenDomain.IsKahler
assert_no_sorry KAWA.OpenDomain.restrictForm
#print axioms KAWA.OpenDomain.restrictForm
end Independent.SectionLocalPotential
namespace Independent.SectionLocalPull
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]
   [IsManifold 𝓘(ℂ,Fin m → ℂ) ω Y] [CompactSpace Y] [T2Space Y]
example (hb : IsKahler b) (hw : IsKahlerRicciFlow b w T) (ht : 0 < T)
    (q : ↥(closedForms m Y)) (hq : IsKahler q)
    (f : C^ω⟮𝓘(ℂ, Fin m → ℂ), Y; 𝓘(ℂ, Fin n → ℂ), X⟯)
    (hz : Tendsto (fun t ↦ topPowerIntegral hq (holomorphicPull f (w t))) (𝓝[<] T) (𝓝 0)) :
    f '' {y | Function.Injective (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) f y)} ⊆ singularitySet w T := by
  rintro _ ⟨y,hy,rfl⟩
  exact mem_singularitySet_of_pullback_volume_zero hb hw ht hq f hz hy

assert_no_sorry KAWA.mem_singularitySet_of_pullback_volume_zero
#print axioms KAWA.mem_singularitySet_of_pullback_volume_zero
end Independent.SectionLocalPull
namespace Independent.SectionLocalRegular
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open TopologicalSpace
local notation "Vec" => (Fin n → ℂ)
example (hb : IsKahler b) (hw : IsKahlerRicciFlow b w T) (hT : 0 < T) :
    singularitySet w T = univ \ {x : X | ∃ U : Set X, x ∈ U ∧ IsOpen U ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t (ht : t ∈ Ico 0 T), ∀ y ∈ U,
        scalarCurvature (w t) (hw.2.2.choose t ht) y ≤ C} ∧
    singularitySet w T = univ \ {x : X | ∃ (U : Opens X) (hx : x ∈ U),
      letI : Nonempty U := ⟨⟨x,hx⟩⟩
      ∃ q : ↥(closedForms n U),
        (∀ e : Chart n U, ∀ z ∈ e.val.target, ∀ v : Vec, v ≠ 0 → 0 < q.val e z ![v,Complex.I • v]) ∧
        ∀ (e : Chart n U) (m : ℕ) (K : Set Vec), IsCompact K → K ⊆ e.val.target →
          TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m ((OpenDomain.restrictForm U (w t)).val e))
            (iteratedFDeriv ℝ m (q.val e)) (𝓝[<] T) K} :=
  singularitySet_characterizations hb hw hT

assert_no_sorry KAWA.local_bounds_of_scalar_upper
#print axioms KAWA.local_bounds_of_scalar_upper
assert_no_sorry KAWA.smoothTerminalOn_of_scalar_upper
#print axioms KAWA.smoothTerminalOn_of_scalar_upper
assert_no_sorry KAWA.singularitySet_characterizations
#print axioms KAWA.singularitySet_characterizations
end Independent.SectionLocalRegular
namespace Independent.SectionLogPole
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open KAWA.Ruled
example {s : ℝ} (hs : 0 < s) :
    Continuous (poleWeight s) ∧
      (∀ x, 0 ≤ poleWeight s x ∧ poleWeight s x ≤ 1) ∧
      (∀ x, 0 < poleWeight s x ↔ x ∉ range exceptional) ∧
      (∀ x, 0 < poleWeight s x →
         ContMDiffAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ poleWeight s) x) :=
  ⟨poleWeight_continuous hs, poleWeight_bounds hs, poleWeight_pos_iff hs, poleWeight_regular hs⟩

assert_no_sorry KAWA.Ruled.divisorRatio
#print axioms KAWA.Ruled.divisorRatio
assert_no_sorry KAWA.Ruled.divisorRatio_continuous
#print axioms KAWA.Ruled.divisorRatio_continuous
assert_no_sorry KAWA.Ruled.divisorRatio_chart
#print axioms KAWA.Ruled.divisorRatio_chart
assert_no_sorry KAWA.Ruled.divisorRatio_bounds
#print axioms KAWA.Ruled.divisorRatio_bounds
assert_no_sorry KAWA.Ruled.divisorRatio_zero_iff
#print axioms KAWA.Ruled.divisorRatio_zero_iff
assert_no_sorry KAWA.Ruled.poleWeight
#print axioms KAWA.Ruled.poleWeight
assert_no_sorry KAWA.Ruled.poleWeight_continuous
#print axioms KAWA.Ruled.poleWeight_continuous
assert_no_sorry KAWA.Ruled.poleWeight_bounds
#print axioms KAWA.Ruled.poleWeight_bounds
assert_no_sorry KAWA.Ruled.poleWeight_pos_iff
#print axioms KAWA.Ruled.poleWeight_pos_iff
assert_no_sorry KAWA.Ruled.poleWeight_regular
#print axioms KAWA.Ruled.poleWeight_regular
assert_no_sorry KAWA.Ruled.poleWeight_levi
#print axioms KAWA.Ruled.poleWeight_levi
end Independent.SectionLogPole
namespace Independent.SectionNoncollapse
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T)) :
    let α := b - T • ricciForm b hb
    let c := classOf n X b - (2 * Real.pi * T) • firstChernClass b hb
    let N := ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hb w t
    classOf n X α = c ∧ IsNef n X c ∧ c ∉ kahlerCone n X ∧
      Tendsto (flowVol hb w) (𝓝[<] T) (𝓝 (topPowerIntegral hb α / (n.factorial : ℝ))) ∧
      (N ↔ 0 < topPowerIntegral hb α) ∧
      (N ↔ (IsNef n X c ∧ 0 < topSelfIntersection hb c)) ∧
      (¬ N ↔ topPowerIntegral hb α = 0) ∧
      (∀ q : ↥(closedForms n X), classOf n X q = c →
        topPowerIntegral hb q = topPowerIntegral hb α) :=
  noncollapse_at_finite_time hb hw

example (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T)) :
    let hf := hw.2.1 T (ENNReal.ofReal_pos.mp hw.1) le_rfl
    (singularitySet w T).Nonempty ∧
      limsup (fun t : ℝ ↦ ⨆ ht : t ∈ Ico 0 T, ⨆ x : X,
        (scalarCurvature (w t) (hf.2.2.choose t ht) x : EReal)) (𝓝[<] T) = ⊤ :=
  corollary_4_8 hb hw

assert_no_sorry KAWA.finite_representative_class
#print axioms KAWA.finite_representative_class
assert_no_sorry KAWA.noncollapse_at_finite_time
#print axioms KAWA.noncollapse_at_finite_time
assert_no_sorry KAWA.corollary_4_8
#print axioms KAWA.corollary_4_8
assert_no_sorry KAWA.flowVol_eq
#print axioms KAWA.flowVol_eq
end Independent.SectionNoncollapse
namespace Independent.SectionNullRay
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open KAWA.Ruled
example (r : ℝ) (hr : 0 < r) :
    surfaceNullLocus (r • ambientForm) = range exceptional := null_ambient_ray hr
example (r : ℝ) (hr : 0 < r) (A : Set Surface) (q : ↥(closedForms 2 Surface)) (p : RegularPiece A) :
    p.mass (r • q) = 0 ↔ p.mass q = 0 := RegularPiece.mass_smul_zero_iff q hr p

assert_no_sorry KAWA.RegularPiece.mass_smul_zero_iff
#print axioms KAWA.RegularPiece.mass_smul_zero_iff
assert_no_sorry KAWA.surfaceNullLocus_smul
#print axioms KAWA.surfaceNullLocus_smul
assert_no_sorry KAWA.Ruled.null_ambient_ray
#print axioms KAWA.Ruled.null_ambient_ray
end Independent.SectionNullRay
namespace Independent.SectionPoint
open KAWA Set Filter GromovHausdorff Metric
open scoped Topology
variable {T : ℝ} (X : ℝ → Type*) [∀ t, MetricSpace (X t)] [∀ t, CompactSpace (X t)] [∀ t, Nonempty (X t)]

example (t : ℝ) (ε : Ioi (0 : ℝ)) :
   (∃ (F : X t → Unit) (G : Unit → X t),
     (∀ x y, |dist x y - dist (F x) (F y)| ≤ ε.val) ∧
     (∀ x y, |dist x y - dist (G x) (G y)| ≤ ε.val) ∧
     (∀ x, dist x (G (F x)) ≤ ε.val) ∧
     (∀ y, dist y (F (G y)) ≤ ε.val)) ↔ diam (univ : Set (X t)) ≤ ε.val :=
  ghClose_point_iff _ ε
example : (∀ ε : Ioi (0 : ℝ), ∀ᶠ t in 𝓝[<] T, GHClose (X t) Unit ε) ↔
      Tendsto (fun t ↦ toGHSpace (X t)) (𝓝[<] T) (𝓝 (toGHSpace Unit)) :=
  (extinction_at_terminal T X).1.symm.trans (extinction_at_terminal T X).2

assert_no_sorry KAWA.ghClose_point_iff
#print axioms KAWA.ghClose_point_iff
assert_no_sorry KAWA.extinction_at_terminal
#print axioms KAWA.extinction_at_terminal
end Independent.SectionPoint
namespace Independent.SectionPrintedVolume
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open KAWA.Ruled
example :
    let S := 1 / (4 * Real.pi)
    ∃ (q : ↥(closedForms 2 Surface)) (hq : IsKahler q) (v : ℝ → ↥(closedForms 2 Surface)),
      classOf 2 Surface q = (2 : ℝ) • Ruled.a - Ruled.b ∧
      0 < S ∧ flowTime q = ENNReal.ofReal S ∧ IsForwardMaximal q v (ENNReal.ofReal S) ∧
      Tendsto (flowVol hq v) (𝓝[<] S) (𝓝 0) ∧
      ¬ (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 S, C⁻¹ ≤ flowVol hq v t) ∧
      topPowerIntegral hq (q - S • ricciForm q hq) = 0 ∧
      0 < topPowerIntegral hq (q - (2 * Real.pi * S) • ricciForm q hq) :=
  printed_volume_counterexample

assert_no_sorry KAWA.Ruled.printed_volume_counterexample
#print axioms KAWA.Ruled.printed_volume_counterexample
end Independent.SectionPrintedVolume
namespace Independent.SectionPullEndpoint
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]
   [IsManifold 𝓘(ℂ,Fin m → ℂ) ω Y] [CompactSpace Y] [T2Space Y]
example (hb : IsKahler b) (hw : IsKahlerRicciFlow b w T) (ht : 0 < T)
    (q : ↥(closedForms m Y)) (hq : IsKahler q)
    (f : C^ω⟮𝓘(ℂ, Fin m → ℂ), Y; 𝓘(ℂ, Fin n → ℂ), X⟯)
    (he : classOf n X p = classOf n X b - (2 * Real.pi * T) • firstChernClass b hb)
    (hz : topPowerIntegral hq (holomorphicPull f p) = 0) :
    Tendsto (fun t ↦ topPowerIntegral hq (holomorphicPull f (w t))) (𝓝[<] T) (𝓝 0) ∧
    f '' {y | Function.Injective (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) f y)} ⊆ singularitySet w T := by
  constructor
  · simpa only [hz] using tendsto_pullback_volume_endpoint hb hw ht hq f he
  rintro _ ⟨y,hy,rfl⟩
  exact mem_singularitySet_of_endpoint_pullback_zero hb hw ht hq f he hz hy

assert_no_sorry KAWA.tendsto_pullback_volume_endpoint
#print axioms KAWA.tendsto_pullback_volume_endpoint
assert_no_sorry KAWA.mem_singularitySet_of_endpoint_pullback_zero
#print axioms KAWA.mem_singularitySet_of_endpoint_pullback_zero
end Independent.SectionPullEndpoint
namespace Independent.SectionRealization
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example (hb : IsKahler b) (hn : IsNef n X a) (hk : a ∉ kahlerCone n X) :
    letI := moduleTopology ℝ (H11 n X)
    (∃ p : ↥(closedForms n X), IsKahler p ∧
      ∃ (T : ℝ) (w : ℝ → ↥(closedForms n X)),
        0 < T ∧ IsForwardMaximal p w (ENNReal.ofReal T) ∧
        Tendsto (fun t ↦ classOf n X (w t)) (𝓝[<] T) (𝓝 a)) ↔
    ∃ r : ℝ, 0 < r ∧ a + r • firstChernClass b hb ∈ kahlerCone n X :=
  proposition_4_1 hb hn hk

example (hb : IsKahler b) (hp : IsKahler p) (hw : IsForwardMaximal p w (ENNReal.ofReal T)) :
    letI := moduleTopology ℝ (H11 n X)
    Tendsto (fun t ↦ classOf n X (w t)) (𝓝[<] T) (𝓝 a) →
      0 < 2 * Real.pi * T ∧ a + (2 * Real.pi * T) • firstChernClass b hb = classOf n X p ∧
      flowTime p = ENNReal.ofReal T :=
  shift_of_finite_limit hb hp hw

example (hb : IsKahler b) (hn : IsNef n X a) (hk : a ∉ kahlerCone n X)
    (hr : 0 < r) (hp : IsKahler p) (he : classOf n X p = a + r • firstChernClass b hb) :
    letI := moduleTopology ℝ (H11 n X)
    let S := r / (2 * Real.pi)
    0 < S ∧ flowTime p = ENNReal.ofReal S ∧
      classOf n X p - (2 * Real.pi * S) • firstChernClass p hp = a ∧
      (∀ t : ℝ, classOf n X p - (2 * Real.pi * t) • firstChernClass p hp =
        (1 - 2 * Real.pi * t / r) • classOf n X p + (2 * Real.pi * t / r) • a) ∧
      (∀ t : ℝ, 0 ≤ t → (classOf n X p - (2 * Real.pi * t) • firstChernClass p hp ∈
        kahlerCone n X ↔ t < S)) ∧
      ∃ v, IsForwardMaximal p v (ENNReal.ofReal S) ∧ v 0 = p ∧
        (∀ t ∈ Ico 0 S, classOf n X (v t) = a + (r - 2 * Real.pi * t) • firstChernClass b hb) ∧
        Tendsto (fun t ↦ classOf n X (v t)) (𝓝[<] S) (𝓝 a) :=
  flow_of_positive_shift hb hn hk hr hp he

assert_no_sorry KAWA.shift_of_finite_limit
#print axioms KAWA.shift_of_finite_limit
assert_no_sorry KAWA.flow_of_positive_shift
#print axioms KAWA.flow_of_positive_shift
assert_no_sorry KAWA.proposition_4_1
#print axioms KAWA.proposition_4_1
end Independent.SectionRealization
namespace Independent.SectionRegularLimit
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open TopologicalSpace
example (hb : IsKahler b) (hw : IsKahlerRicciFlow b w T) (ht : 0 < T)
    (U : Opens X) [Nonempty U] (hu : (U : Set X) = (singularitySet w T)ᶜ) :
    ∃ g : ↥(closedForms n U), OpenDomain.IsKahler g ∧ SmoothTerminalOn U w T g :=
  (smooth_limit_iff_regular hb hw ht U).mpr hu.subset

assert_no_sorry KAWA.smooth_limit_iff_regular
#print axioms KAWA.smooth_limit_iff_regular
assert_no_sorry KAWA.smooth_limit_of_poles
#print axioms KAWA.smooth_limit_of_poles
end Independent.SectionRegularLimit
namespace Independent.SectionSingularAnalytic
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open KAWA.Ruled
example (q : ↥(closedForms 2 Surface)) (hq : IsKahler q)
    (v : ℝ → ↥(closedForms 2 Surface)) (hv : IsForwardMaximal q v (ENNReal.ofReal T)) :
    IsAnalyticSubvariety (Fin 2 → ℂ) (singularitySet v T) ∧
      ((∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hq v t) ↔
        singularitySet v T = range exceptional) ∧
      (Tendsto (flowVol hq v) (𝓝[<] T) (𝓝 0) ↔ singularitySet v T = univ) :=
  blowup_singular_dichotomy hq hv
example (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T))
    (hn : ¬ ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hb w t) :
    IsAnalyticSubvariety (Fin n → ℂ) (singularitySet w T) :=
  collapsed_singularity_analytic hb hw hn

assert_no_sorry KAWA.Ruled.blowup_singular_dichotomy
#print axioms KAWA.Ruled.blowup_singular_dichotomy
assert_no_sorry KAWA.collapsed_singularity_analytic
#print axioms KAWA.collapsed_singularity_analytic
end Independent.SectionSingularAnalytic
namespace Independent.SectionSurfaceDensity
open KAWA Set Filter
open scoped Topology
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open KAWA.Ruled
open scoped Manifold ContDiff ComplexOrder
example (p : RegularPiece (range exceptional)) :
    p.mass ((2 * Real.pi)⁻¹ • ambientForm) = 0 :=
  (regularMass_zero_iff _).mp exceptional_zero_mass p
example (f : Chart 2 Surface) (z : Fin 2 → ℂ) (hz : z ∈ f.val.target)
    (hx : f.val.symm z ∉ range exceptional) :
    (metricMatrix ((2 * Real.pi)⁻¹ • ambientForm) f z).PosDef :=
  normalized_ambient_positive f hz hx
example (e : OpenPartialHomeomorph Surface (Fin 2 → ℂ))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ,Fin 2 → ℂ) ω Surface)
    (f : Chart 2 Surface) (ζ : ℂ) (hz : curveAxis ζ ∈ e.target)
    (hx : e.symm (curveAxis ζ) ∈ f.val.source) :
    ContinuousAt (curveDensity ((2 * Real.pi)⁻¹ • ambientForm) e f) ζ ∧
      curveVector e f ζ ≠ 0 :=
  curveDensity_regular _ he f hz hx

example {A : Set Surface} {x : Surface} (hx : x ∈ interior A) (hne : x ∉ range exceptional) :
    regularMass ((2 * Real.pi)⁻¹ • ambientForm) A ≠ 0 :=
  positive_interior_mass hx hne
example {A : Set Surface} {x : Surface} {e : OpenPartialHomeomorph Surface (Fin 2 → ℂ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ,Fin 2 → ℂ) ω Surface)
    (hx : x ∈ e.source) (ha : x ∈ A) (hne : x ∉ range exceptional)
    (hA : ∀ y ∈ e.source, y ∈ A ↔ e y 1 = 0) :
    regularMass ((2 * Real.pi)⁻¹ • ambientForm) A ≠ 0 :=
  positive_curve_mass he hx ha hne hA
assert_no_sorry KAWA.Ruled.positive_curve_mass
#print axioms KAWA.Ruled.positive_curve_mass
assert_no_sorry KAWA.Ruled.positive_interior_mass
#print axioms KAWA.Ruled.positive_interior_mass
assert_no_sorry KAWA.Ruled.exceptional_density_zero_of_entry
#print axioms KAWA.Ruled.exceptional_density_zero_of_entry
assert_no_sorry KAWA.Ruled.exceptional_zero_mass_of_entry
#print axioms KAWA.Ruled.exceptional_zero_mass_of_entry
assert_no_sorry KAWA.Ruled.exceptional_interior_empty
#print axioms KAWA.Ruled.exceptional_interior_empty
assert_no_sorry KAWA.Ruled.exceptional_density_zero
#print axioms KAWA.Ruled.exceptional_density_zero
assert_no_sorry KAWA.Ruled.exceptional_zero_mass
#print axioms KAWA.Ruled.exceptional_zero_mass
assert_no_sorry KAWA.Ruled.normalized_ambient_positive
#print axioms KAWA.Ruled.normalized_ambient_positive
assert_no_sorry KAWA.Ruled.axis_continuous
#print axioms KAWA.Ruled.axis_continuous
assert_no_sorry KAWA.Ruled.surfaceDensity_continuous
#print axioms KAWA.Ruled.surfaceDensity_continuous
assert_no_sorry KAWA.Ruled.curveDensity_regular
#print axioms KAWA.Ruled.curveDensity_regular
end Independent.SectionSurfaceDensity
namespace Independent.SectionSurfaceFlow
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open KAWA.Ruled MeasureTheory
open scoped ComplexOrder MatrixOrder
private local instance : MeasurableSpace Surface := borel Surface
example (q : ↥(closedForms 2 Surface)) (hq : IsKahler q)
    (v : ℝ → ↥(closedForms 2 Surface)) (hv : IsForwardMaximal q v (ENNReal.ofReal T))
    (hn : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hq v t) :
    letI := moduleTopology ℝ (H11 2 Surface)
    ∃ r : ℝ, 0 < r ∧
      let β := r • ambientForm
      classOf 2 Surface β = classOf 2 Surface (q - T • ricciForm q hq) ∧
      Tendsto (fun t ↦ classOf 2 Surface (v t)) (𝓝[<] T) (𝓝 (classOf 2 Surface β)) ∧
      Tendsto (fun t ↦ period false (v t)) (𝓝[<] T) (𝓝 0) ∧
      singularitySet v T = surfaceNullLocus β ∧ surfaceNullLocus β = range exceptional ∧
      IsAnalyticSubvariety (Fin 2 → ℂ) (singularitySet v T) ∧
      (∃ g : ↥(closedForms 2 offExceptional), OpenDomain.IsKahler g ∧
          SmoothTerminalOn offExceptional v T g) ∧
      ∃ ψ : Surface → WithBot ℝ, UpperSemicontinuous ψ ∧
        (∀ Θ : PositiveVolume 2 Surface,
          Integrable (fun x ↦ (ψ x).unbotD 0) (positiveVolumeMeasure hq Θ) ∧
          ∀ᵐ x ∂positiveVolumeMeasure hq Θ, ψ x ≠ ⊥) ∧
        (∀ x, ψ x = ⊥ ↔ x ∈ surfaceNullLocus β) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ (e : Chart 2 Surface) z, z ∈ e.val.target →
          e.val.symm z ∉ surfaceNullLocus β →
          ε • metricMatrix q e z ≤ metricMatrix β e z +
            leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z) := by
  obtain ⟨r,hr,hc,hl,_,hg,hS,hE,ha⟩ := noncollapsed_surface_flow hq hv hn
  obtain ⟨_,ψ,hψ,_,hI,hz,_,hB⟩ := ray_barrier hq hr
  exact ⟨r,hr,hc,hl,(noncollapsed_endpoint_ray hq hv hn).2,hS,hE,ha.analytic,hg,ψ,hψ,hI,hz,hB⟩

assert_no_sorry KAWA.Ruled.ray_barrier
#print axioms KAWA.Ruled.ray_barrier
assert_no_sorry KAWA.Ruled.noncollapsed_endpoint_ray
#print axioms KAWA.Ruled.noncollapsed_endpoint_ray
assert_no_sorry KAWA.Ruled.noncollapsed_surface_flow
#print axioms KAWA.Ruled.noncollapsed_surface_flow
end Independent.SectionSurfaceFlow
namespace Independent.SectionSurfaceMass
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin 2 → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin 2 → ℂ) ω Y] [T2Space Y] [CompactSpace Y]
  (q : ↥(closedForms 2 Y))
example (y : Y) : y ∈ surfaceNullLocus q ↔
    ∃ A : Set Y, IsIrreducibleAnalyticSubvariety (Fin 2 → ℂ) A ∧ A.Nontrivial ∧
      (∀ p : RegularPiece A, p.mass q = 0) ∧ y ∈ A := by
  change (∃ A : Set Y, IsIrreducibleAnalyticSubvariety (Fin 2 → ℂ) A ∧ A.Nontrivial ∧ regularMass q A = 0 ∧ y ∈ A) ↔ _
  simp only [regularMass_zero_iff]
example (e : OpenPartialHomeomorph Y (Fin 2 → ℂ)) (f : Chart 2 Y) (ζ : ℂ) :
    curveDensity q e f ζ =
      let u := fderiv ℂ (f.val ∘ e.symm) ![ζ,0] ![1,0]
      q.val f (f.val (e.symm ![ζ,0])) ![u, Complex.I • u] := rfl
example (f : Chart 2 Y) (z : Fin 2 → ℂ) :
    surfaceDensity q f z = 8 * (metricMatrix q f z).det.re := rfl

assert_no_sorry KAWA.curveAxis
#print axioms KAWA.curveAxis
assert_no_sorry KAWA.curveVector
#print axioms KAWA.curveVector
assert_no_sorry KAWA.curveDensity
#print axioms KAWA.curveDensity
assert_no_sorry KAWA.surfaceDensity
#print axioms KAWA.surfaceDensity
assert_no_sorry KAWA.RegularPiece
#print axioms KAWA.RegularPiece
assert_no_sorry KAWA.RegularPiece.carrier
#print axioms KAWA.RegularPiece.carrier
assert_no_sorry KAWA.RegularPiece.mass
#print axioms KAWA.RegularPiece.mass
assert_no_sorry KAWA.regularMass
#print axioms KAWA.regularMass
assert_no_sorry KAWA.regularMass_zero_iff
#print axioms KAWA.regularMass_zero_iff
assert_no_sorry KAWA.surfaceNullLocus
#print axioms KAWA.surfaceNullLocus
end Independent.SectionSurfaceMass
namespace Independent.SectionSurfaceNull
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open KAWA.Ruled
open scoped ComplexOrder
local notation "V" => (Fin 2 → ℂ)
local notation "L" => ((2 * Real.pi)⁻¹ • ambientForm)
example (x : Surface) : x ∈ range exceptional ↔
    ∃ A : Set Surface, IsIrreducibleAnalyticSubvariety V A ∧ A.Infinite ∧
      (∀ p : RegularPiece A, p.mass L = 0) ∧ x ∈ A := by
  rw [← null_a.2.1]
  constructor
  · rintro ⟨A,ha,hn,hz,hx⟩
    exact ⟨A,ha,ha.nontrivial_iff_infinite.mp hn,(regularMass_zero_iff L).mp hz,hx⟩
  · rintro ⟨A,ha,hn,hz,hx⟩
    exact ⟨A,ha,ha.nontrivial_iff_infinite.mpr hn,(regularMass_zero_iff L).mpr hz,hx⟩
example {A : Set Surface} (ha : IsIrreducibleAnalyticSubvariety V A) (hi : A.Infinite)
    {x : Surface} (hx : x ∈ A) (he : x ∉ range exceptional) : regularMass L A ≠ 0 :=
  regularMass_ne_zero_of_meets_complement ha hi.nontrivial ⟨x,hx,he⟩
example {p : ↥(closedForms 2 Surface)} {v : ℝ → ↥(closedForms 2 Surface)}
    (hp : IsKahler p) (hc : classOf 2 Surface p = (4 : ℝ) • Ruled.a - Ruled.b)
    (hv : IsForwardMaximal p v (ENNReal.ofReal (1/(2 * Real.pi)))) :
    singularitySet v (1/(2 * Real.pi)) = surfaceNullLocus L :=
  (singularitySet_analytic_example_4_2 hp hc hv).1.trans null_a.2.1.symm

assert_no_sorry KAWA.Ruled.exceptional_nontrivial
#print axioms KAWA.Ruled.exceptional_nontrivial
assert_no_sorry KAWA.Ruled.regularMass_ne_zero_of_meets_complement
#print axioms KAWA.Ruled.regularMass_ne_zero_of_meets_complement
assert_no_sorry KAWA.Ruled.null_a
#print axioms KAWA.Ruled.null_a
end Independent.SectionSurfaceNull
namespace Independent.SectionTorus
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example :
    let Y := ℂ ⧸ (Submodule.span ℤ (Set.range Complex.basisOneI)).toAddSubgroup
    letI : CompactSpace Y := Torus.compact_basis_quotient Complex.basisOneI
    letI := moduleTopology ℝ (H11 1 Y)
    CompactSpace Y ∧ (∃ q : ↥(closedForms 1 Y), IsKahler q) ∧
    (0 : H11 1 Y) ∈ closure (kahlerCone 1 Y : Set (H11 1 Y)) ∧
    (0 : H11 1 Y) ∉ kahlerCone 1 Y ∧
    ¬ ∃ p : ↥(closedForms 1 Y), IsKahler p ∧
      ∃ (T : ℝ) (w : ℝ → ↥(closedForms 1 Y)), 0 < T ∧
        IsForwardMaximal p w (ENNReal.ofReal T) ∧
        Tendsto (fun t ↦ classOf 1 Y (w t)) (𝓝[<] T) (𝓝 0) :=
  square_torus_unrealizable

assert_no_sorry KAWA.nef_zero_of_metric
#print axioms KAWA.nef_zero_of_metric
assert_no_sorry KAWA.torus_unrealizable
#print axioms KAWA.torus_unrealizable
assert_no_sorry KAWA.square_torus_unrealizable
#print axioms KAWA.square_torus_unrealizable
end Independent.SectionTorus
namespace Independent.SectionWeightedExample
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open KAWA.Ruled MeasureTheory
private local instance : MeasurableSpace Surface := borel Surface
open scoped ComplexOrder MatrixOrder
local notation "V" => (Fin 2 → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ,V), Surface; 𝓘(ℝ,ℝ), ℝ⟯
example :
    let S := 1 / (2 * Real.pi)
    let s := (4 * Real.pi)⁻¹
    let α := (2*s) • ambientForm
    let ψ := poleLog s
    ∃ (q : ↥(closedForms 2 Surface)) (hq : IsKahler q) (v : ℝ → ↥(closedForms 2 Surface))
      (χ : ↥(closedForms 2 Surface)) (Ω : PositiveVolume 2 Surface) (ε : ℝ),
      IsForwardMaximal q v (ENNReal.ofReal S) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 S, C⁻¹ ≤ flowVol hq v t) ∧
      ricciVolume Ω = -χ ∧ q + S • χ = α ∧ 0 < ε ∧
      (∀ Θ : PositiveVolume 2 Surface,
        Integrable (fun x ↦ (ψ x).unbotD 0) (positiveVolumeMeasure hq Θ) ∧
        ∀ᵐ x ∂positiveVolumeMeasure hq Θ, ψ x ≠ ⊥) ∧
      (∃ φ : ℝ → FunR, φ 0 = 0 ∧
        (∀ t ∈ Ico 0 S, v t = q + t • χ + ddC 2 Surface (φ t)) ∧
        ∀ ν : ℝ, 0 < ν → ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 S, ∀ x ∈ (surfaceNullLocus α)ᶜ,
          ν * (ψ x).unbotD 0 - C ≤ φ t x) ∧
      ∀ ν : ℝ, 2 ≤ ν →
        (∃ ρ : FunR, IsKahler (α + ddC 2 Surface ρ + (ν * ε) • q)) ∧
        ∀ ρ : FunR,
          let f := fun y ↦ ν * (ψ y).unbotD 0 + (1 - ν) * ρ y
          ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (S - δ) (S + δ),
            ∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∉ surfaceNullLocus α →
              (ν^2 * ε / 2) • metricMatrix q e z ≤ metricMatrix (q + t • χ) e z +
                leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z) := by
  obtain ⟨q,hq,hc⟩ := example_4_2_initial
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hi,v,χ,Ω,ε,hv,hV,hΩ,hχ,hε,_,_,⟨φ,_,h₀,he,hφ⟩,h⟩ := weighted_example_4_2 hq hc
  exact ⟨q,hq,v,χ,Ω,ε,hv,hV,hΩ,hχ,hε,hi,⟨φ,h₀,fun t ht ↦ (he t ht).1,hφ⟩,fun ν hν ↦ ⟨(h ν hν).1,fun ρ ↦ ((h ν hν).2 ρ).2⟩⟩

assert_no_sorry KAWA.Ruled.poleLog_integrable
#print axioms KAWA.Ruled.poleLog_integrable
assert_no_sorry KAWA.Ruled.weighted_example_4_2
#print axioms KAWA.Ruled.weighted_example_4_2
end Independent.SectionWeightedExample
namespace Independent.SectionWeightedLog
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open KAWA.Ruled
example (s : ℝ) (hs : 0 < s) :
  UpperSemicontinuous (poleLog s) ∧ (∀ x : Surface, poleLog s x ≤ 0) ∧
  (∀ x : Surface, poleLog s x = ⊥ ↔ x ∈ range exceptional) ∧
  (∀ x : Surface, x ∉ range exceptional →
    ContMDiffAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ,ℝ) ∞ (Real.log ∘ poleWeight s) x ∧
      ∀ᶠ y in 𝓝 x, poleLog s y = ↑(Real.log (poleWeight s y))) :=
  ⟨poleLog_usc hs,poleLog_nonpos hs,poleLog_bot_iff hs,fun _ hx ↦ poleLog_smooth_off hs hx⟩

assert_no_sorry KAWA.Ruled.poleLog
#print axioms KAWA.Ruled.poleLog
assert_no_sorry KAWA.Ruled.singularExp_poleLog
#print axioms KAWA.Ruled.singularExp_poleLog
assert_no_sorry KAWA.Ruled.poleLog_usc
#print axioms KAWA.Ruled.poleLog_usc
assert_no_sorry KAWA.Ruled.poleLog_nonpos
#print axioms KAWA.Ruled.poleLog_nonpos
assert_no_sorry KAWA.Ruled.poleLog_bot_iff
#print axioms KAWA.Ruled.poleLog_bot_iff
assert_no_sorry KAWA.Ruled.poleLog_eq
#print axioms KAWA.Ruled.poleLog_eq
assert_no_sorry KAWA.Ruled.poleLog_smooth_off
#print axioms KAWA.Ruled.poleLog_smooth_off
assert_no_sorry KAWA.Ruled.poleLog_unbot
#print axioms KAWA.Ruled.poleLog_unbot
assert_no_sorry KAWA.Ruled.poleLog_regular
#print axioms KAWA.Ruled.poleLog_regular
end Independent.SectionWeightedLog
namespace Independent.SectionWeightedObstruction
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open KAWA.Ruled
open scoped MatrixOrder ComplexOrder
local notation "V" => (Fin 2 → ℂ)
example (q : ↥(closedForms 2 Surface)) (hq : IsKahler q)
    (s ε ν : ℝ) (hs : 0 < s) (hν : 2 ≤ ν) (hd : 0 < ν^2*ε/2)
    (ρ : C^∞⟮𝓘(ℝ,V), Surface; 𝓘(ℝ,ℝ), ℝ⟯) :
    let F := fun x ↦ ν * Real.log (poleWeight s x) + (1 - ν) * ρ x
    ¬ ∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∉ range exceptional →
      (ν^2*ε/2) • metricMatrix q e z ≤ metricMatrix ((2*s) • ambientForm) e z +
      leviMatrix (fderiv ℝ (fderiv ℝ (F ∘ e.val.symm)) z) :=
  weighted_pole_obstruction hq hs hν ρ hd

assert_no_sorry KAWA.Ruled.weighted_pole_levi
#print axioms KAWA.Ruled.weighted_pole_levi
assert_no_sorry KAWA.Ruled.weighted_pole_obstruction
#print axioms KAWA.Ruled.weighted_pole_obstruction
end Independent.SectionWeightedObstruction
namespace Independent.SectionWeightedRicci
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open KAWA.Ruled MeasureTheory
open scoped ComplexOrder MatrixOrder
private local instance : MeasurableSpace Surface := borel Surface
local notation "V" => (Fin 2 → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ,V), Surface; 𝓘(ℝ,ℝ), ℝ⟯
example :
    let S := 1 / (2 * Real.pi)
    let s := (4 * Real.pi)⁻¹
    let α := (2*s) • ambientForm
    ∃ (q : ↥(closedForms 2 Surface)) (hq : IsKahler q)
      (v : ℝ → ↥(closedForms 2 Surface)) (ε : ℝ) (ψ : Surface → WithBot ℝ),
      let β := q - S • ricciForm q hq
      let B := fun t : ℝ ↦ S⁻¹ • ((S - t) • q + t • β)
      IsForwardMaximal q v (ENNReal.ofReal S) ∧ classOf 2 Surface β = Ruled.a ∧
      0 < ε ∧ UpperSemicontinuous ψ ∧
      (∀ Θ : PositiveVolume 2 Surface,
        Integrable (fun x ↦ (ψ x).unbotD 0) (positiveVolumeMeasure hq Θ) ∧
        ∀ᵐ x ∂positiveVolumeMeasure hq Θ, ψ x ≠ ⊥) ∧
      (∃ φ : ℝ → FunR, φ 0 = 0 ∧
        (∀ t ∈ Ico 0 S, v t = B t + ddC 2 Surface (φ t)) ∧
        ∀ ν : ℝ, 0 < ν → ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 S, ∀ x ∈ (surfaceNullLocus α)ᶜ,
          ν * (ψ x).unbotD 0 - C ≤ φ t x) ∧
      ∀ ν : ℝ, 2 ≤ ν →
        (∃ ρ : FunR, IsKahler (β + ddC 2 Surface ρ + (ν * ε) • q)) ∧
        ∀ ρ : FunR,
          let f := fun y ↦ ν * (ψ y).unbotD 0 + (1 - ν) * ρ y
          ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (S - δ) (S + δ),
            ∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∉ surfaceNullLocus α →
              (ν^2 * ε / 2) • metricMatrix q e z ≤ metricMatrix (B t) e z +
                leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z) := by
  intro S s α
  obtain ⟨q,hq,hc⟩ := example_4_2_initial
  obtain ⟨_,_,hb,_,_,_,_,u,ε,v,_,_,hε,hv,_,husc,_,_,_,hi,_,⟨φ,_,h₀,he,hφ⟩,h⟩ :=
    weighted_ricci_obstruction hq hc
  exact ⟨q,hq,v,ε,(fun x ↦ poleLog s x + (u x : WithBot ℝ)),hv,hb,hε,husc,hi,
    ⟨φ,h₀,fun t ht ↦ (he t ht).1,hφ⟩,fun ν hν ↦ ⟨(h ν hν).1,fun ρ ↦ ((h ν hν).2 ρ).2⟩⟩

assert_no_sorry KAWA.Ruled.weighted_ricci_obstruction
#print axioms KAWA.Ruled.weighted_ricci_obstruction
end Independent.SectionWeightedRicci
namespace Independent.SectionWeightedTransfer
open KAWA Set Filter
open scoped Manifold ContDiff ENNReal Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T r : ℝ} {a : H11 n X}
local notation "RealFn" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open KAWA.Ruled MeasureTheory
open scoped ComplexOrder MatrixOrder
private local instance : MeasurableSpace Surface := borel Surface
local notation "V" => (Fin 2 → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ,V), Surface; 𝓘(ℝ,ℝ), ℝ⟯
example (p β : ↥(closedForms 2 Surface)) (hp : IsKahler p) (s : ℝ) (hs : 0 < s)
    (hc : classOf 2 Surface ((2*s) • ambientForm) = classOf 2 Surface β) :
    ∃ u : FunR, (2*s) • ambientForm = β + ddC 2 Surface u ∧
      let ψ := fun x ↦ poleLog s x + (u x : WithBot ℝ)
      UpperSemicontinuous ψ ∧ (∀ x, ψ x ≤ 0) ∧ (∀ x, ψ x = ⊥ ↔ x ∈ range exceptional) ∧
      ∀ Θ : PositiveVolume 2 Surface,
        Integrable (fun x ↦ (ψ x).unbotD 0) (positiveVolumeMeasure hp Θ) ∧
        ∀ᵐ x ∂positiveVolumeMeasure hp Θ, ψ x ≠ ⊥ := by
  obtain ⟨u,he,hu⟩ := nonpositive_change hc
  obtain ⟨h₁,h₂,h₃,_,h₄,_⟩ := shifted_pole_properties hp hs u hu
  exact ⟨u,he,h₁,h₂,h₃,h₄⟩

assert_no_sorry KAWA.Ruled.nonpositive_change
#print axioms KAWA.Ruled.nonpositive_change
assert_no_sorry KAWA.Ruled.shifted_pole_properties
#print axioms KAWA.Ruled.shifted_pole_properties
assert_no_sorry KAWA.Ruled.shifted_weighted_levi
#print axioms KAWA.Ruled.shifted_weighted_levi
end Independent.SectionWeightedTransfer
