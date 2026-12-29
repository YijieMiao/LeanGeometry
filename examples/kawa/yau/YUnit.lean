module

public import YBalance

/-! # The weak equation from the integrated semigroup identity -/

public section
noncomputable section
namespace KAWA.Yau
open KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

/-- Integrate first in positive time and then against the source. Only the
time-one density needs to be smooth. -/
theorem integrated_balance [NeZero n] [ConnectedSpace X] (hp : IsKahler p)
    (ν : @Measure X (borel X)) [IsFiniteMeasure ν] (a : FunR)
    (hm : ν.real univ = ∫ x, a x ∂μ(hp))
    (H : ℝ → X → X → ℝ)
    (hc : ContinuousOn (fun p : ℝ × X × X ↦ H p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ univ))
    (hn : ∀ t : ℝ, 0 < t → ∀ x y, 0 ≤ H t x y)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, (∫ y, H t x y ∂μ(hp)) = 1)
    (ρ : FunR)
    (hρ : ∀ g : FunR, (∫ x, ∫ y, H 1 x y * g y ∂μ(hp) ∂ν) =
        ∫ y, g y * ρ y ∂μ(hp))
    (hpair : ∀ (g : FunR) (x : X),
      2 * (∫ t in Ioc (0 : ℝ) 1, ∫ y, H t x y *
        metricTrace hp (ddC n X g) y ∂μ(hp)) =
        (∫ y, H 1 x y * g y ∂μ(hp)) - g x) :
    ∃ ψ : X → EReal, UpperSemicontinuous ψ ∧ (∀ x, ψ x ≠ ⊤) ∧
      (∀ᵐ x ∂μ(hp), ψ x ≠ ⊥) ∧ Integrable (fun x ↦ (ψ x).toReal) μ(hp) ∧
      ∀ g : FunR, (∫ x, metricTrace hp (ddC n X g) x * (ψ x).toReal ∂μ(hp)) =
        (∫ x, g x ∂ν) - ∫ x, g x * a x ∂μ(hp) := by
  let : IsFiniteMeasure μ(hp) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact V X
  obtain ⟨P,hP,hfin,hi,hf⟩ := integrated_kernel μ(hp) ν H
    (hc.mono (fun _ h ↦ ⟨h.1.1, mem_univ _⟩))
    (fun t ht ↦ hn t ht.1) (fun t ht ↦ hh t ht.1)
  have hmass : (∫ y, ρ y ∂μ(hp)) = ∫ y, a y ∂μ(hp) := by
    have h := hρ 1
    change (∫ x, ∫ y, H 1 x y * 1 ∂μ(hp) ∂ν) = ∫ y, 1 * ρ y ∂μ(hp) at h
    simp_rw [mul_one, one_mul, hh 1 one_pos] at h
    rw [integral_const, smul_eq_mul, mul_one] at h
    exact h.symm.trans hm
  apply balance hp ν a ρ hmass P hP hfin hi
  intro g
  have h1 : Continuous (fun z : X × X ↦ H 1 z.1 z.2) :=
    hc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ ↦ ⟨one_pos, mem_univ _⟩)
  have h2 : Integrable (fun z : X × X ↦ H 1 z.1 z.2 * g z.2) (ν.prod μ(hp)) :=
    (h1.mul (g.contMDiff.continuous.comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg : Integrable (fun x ↦ g x) ν :=
    g.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hf _ (metricTrace hp (ddC n X g)).contMDiff.continuous, ← integral_const_mul]
  simp_rw [hpair g]
  rw [integral_sub h2.integral_prod_left hg, hρ g]

end KAWA.Yau
