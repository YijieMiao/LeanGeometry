module

import KAWAYau

import Mathlib.Util.AssertNoSorry

open KAWA KAWA.Yau KAWA.Mass
open DifferentialGeometry MeasureTheory Set Filter
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology ENNReal

set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
attribute [local instance] realEuclideanModel_manifold

example {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : ℝ → X → X → ℝ)
    (hc : ContinuousOn (fun p : ℝ × X × X ↦ H p.1 p.2.1 p.2.2)
      (Ioc 0 1 ×ˢ (univ ×ˢ univ)))
    (hn : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y, 0 ≤ H t x y)
    (hm : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, (∫ y, H t x y ∂μ) = 1) :
    ∃ P : X → ℝ≥0∞, LowerSemicontinuous P ∧ (∀ᵐ y ∂μ, P y ≠ ⊤) ∧
      Integrable (fun y ↦ (P y).toReal) μ ∧
      ∀ f : X → ℝ, Continuous f →
        (∫ y, f y * (P y).toReal ∂μ) = ∫ x, ∫ t in Ioc (0 : ℝ) 1,
          ∫ y, H t x y * f y ∂μ ∂volume ∂ν :=
  integrated_kernel μ ν H hc hn hm

example {X : Type*} [TopologicalSpace X] (P : X → ℝ≥0∞) (hP : LowerSemicontinuous P)
    (g : X → ℝ) (hg : Continuous g) :
    ∃ ψ : X → EReal, UpperSemicontinuous ψ ∧ (∀ x, ψ x ≠ ⊤) ∧
      (∀ x, ψ x = ⊥ ↔ P x = ⊤) ∧ ∀ x, P x ≠ ⊤ → (ψ x).toReal = g x - 2 * (P x).toReal :=
  upper_representative P hP g hg

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν] {F : X → X → ℝ}
    (hF : ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞ F.uncurry) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ∫ x, F x y ∂ν) :=
  integral_contMDiff ν hF

example {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (F : X → X → ℝ) (hF : Continuous F.uncurry) (g : X → ℝ) (hg : Continuous g) :
    (∫ x, ∫ y, F x y * g y ∂μ ∂ν) = ∫ y, g y * (∫ x, F x y ∂ν) ∂μ :=
  kernel_pairing ν μ hF hg

section
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {p b q : ↥(closedForms n X)}
local notation "Sm" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

example (hp : IsKahler p) (hq : IsKahler q) (g : Sm) (c : ℝ) (x : X) :
    HasDerivAt (fun t : ℝ ↦ Real.log (relativeDet hp (q + t • ddC n X g) x) + t * c)
      (complexLaplacian hq g x + c) 0 :=
  log_derivative hp hq g c x

variable [ConnectedSpace X]

example [NeZero n] (hq : IsKahler q) (f : Sm) :
    ∃! z : Sm × ℝ, (∫ x, z.1 x ∂μ(hq)) = 0 ∧
      ∀ x, complexLaplacian hq z.1 x + z.2 = f x :=
  normalized_trace_unique hq f

example [NeZero n] (hp : IsKahler p) (hq : IsKahler q) (f : Sm) :
    ∃! z : Sm × ℝ, (∫ x, z.1 x ∂μ(hq)) = 0 ∧ ∀ x, HasDerivAt (fun t : ℝ ↦
        Real.log (relativeDet hp (q + t • ddC n X z.1) x) + t * z.2) (f x) 0 :=
  normalized_log_derivative_unique hp hq f

example (hp : IsKahler p) :
    (∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : Sm,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x) ↔
    (∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (F : Sm),
      (∫ x, (Real.exp (F x) - 1) ∂μ(hb)) = 0 →
      ∃! u : Sm, sSup (Set.range ⇑u) = 0 ∧ IsKahler (b + ddC n X u) ∧
        ∀ x, relativeDet hb (b + ddC n X u) x = Real.exp (F x)) :=
  prescribed_iff_normalized hp

example [NeZero n] (hp : IsKahler p) (ha : IsNef n X (classOf n X b))
    (hv : 0 < topPowerIntegral hp b)
    (h : ∀ (a : ↥(closedForms n X)) (ha : IsKahler a) (F : Sm),
      (∫ x, (Real.exp (F x) - 1) ∂μ(ha)) = 0 →
      ∃! u : Sm, sSup (Set.range ⇑u) = 0 ∧ IsKahler (a + ddC n X u) ∧
        ∀ x, relativeDet ha (a + ddC n X u) x = Real.exp (F x)) :
    let M := mixedPowerIntegral hp b (Finset.univ.erase (0 : Fin n))
    let t := topPowerIntegral hp b / ((n : ℝ) * M)
    0 < M ∧ 0 < t ∧ HasLocalRealization hp b t :=
  ratio_realization hp ha hv ((prescribed_iff_normalized hp).mpr h)
end

section
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {b : ↥(closedForms 1 X)}
local notation "Sm" => C^∞⟮𝓘(ℝ, Fin 1 → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel 1) X (realMetric h)

example (hb : IsKahler b) (F : Sm) (hm : (∫ x, (Real.exp (F x) - 1) ∂μ(hb)) = 0) :
    ∃! u : Sm, sSup (Set.range ⇑u) = 0 ∧ IsKahler (b + ddC 1 X u) ∧
      ∀ x, relativeDet hb (b + ddC 1 X u) x = Real.exp (F x) :=
  (prescribed_iff_normalized hb).mp (curve_prescribed hb) b hb F hm
end
assert_no_sorry KAWA.Yau.integrated_kernel
#print axioms KAWA.Yau.integrated_kernel
assert_no_sorry KAWA.Yau.upper_representative
#print axioms KAWA.Yau.upper_representative
assert_no_sorry KAWA.Yau.integral_contMDiff
#print axioms KAWA.Yau.integral_contMDiff
assert_no_sorry KAWA.Yau.kernel_pairing
#print axioms KAWA.Yau.kernel_pairing
assert_no_sorry KAWA.Yau.log_derivative
#print axioms KAWA.Yau.log_derivative
assert_no_sorry KAWA.Yau.normalized_trace_unique
#print axioms KAWA.Yau.normalized_trace_unique
assert_no_sorry KAWA.Yau.normalized_log_derivative_unique
#print axioms KAWA.Yau.normalized_log_derivative_unique
assert_no_sorry KAWA.Yau.prescribed_iff_normalized
#print axioms KAWA.Yau.prescribed_iff_normalized
