module

public import YLinear
public import YKernel
public import YUpper
public import MLift
public import MAdjoint

/-! # Balancing a singular measure by smooth Poisson inversion -/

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

variable [NeZero n] [ConnectedSpace X]

/-- Solvability with the exact mean compatibility condition. -/
theorem smooth_centered (hp : IsKahler p) (f : FunR) (h : (∫ x, f x ∂μ(hp)) = 0) :
    ∃ u : FunR, ∀ x, metricTrace hp (ddC n X u) x = f x := by
  let : IsFiniteMeasure μ(hp) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  obtain ⟨⟨u,c⟩,⟨_,hu⟩,_⟩ := normalized_trace_unique hp f
  have hv := mass_positive hp (f := fun _ ↦ 1) continuous_const (fun _ ↦ zero_lt_one)
  rw [integral_const, smul_eq_mul, mul_one] at hv
  have hd := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp)
    (metricTrace hp (ddC n X u)).contMDiff.continuous
  have he : (∫ x, metricTrace hp (ddC n X u) x + c ∂μ(hp)) = 0 :=
    (integral_congr_ae (Eventually.of_forall hu)).trans h
  rw [integral_add hd (integrable_const c), integral_metricTrace_exact hp (isExactForm_ddC u),
    zero_add, integral_const, smul_eq_mul] at he
  have hc := (mul_eq_zero.mp he).resolve_left hv.ne'
  exact ⟨u, fun x ↦ by simpa only [hc, add_zero] using hu x⟩

open scoped ENNReal in
/-- The heat potential accounts for the difference between the given measure
and its time-one regularization. The smooth correction accounts for the rest. -/
theorem balance (hp : IsKahler p) (ν : @Measure X (borel X)) (a ρ : FunR)
    (hm : (∫ x, ρ x ∂μ(hp)) = ∫ x, a x ∂μ(hp))
    (P : X → ℝ≥0∞) (hP : LowerSemicontinuous P) (hfin : ∀ᵐ x ∂μ(hp), P x ≠ ⊤)
    (hi : Integrable (fun x ↦ (P x).toReal) μ(hp))
    (he : ∀ g : FunR, 2 * (∫ y, metricTrace hp (ddC n X g) y * (P y).toReal ∂μ(hp)) =
      (∫ y, g y * ρ y ∂μ(hp)) - ∫ x, g x ∂ν) :
    ∃ ψ : X → EReal, UpperSemicontinuous ψ ∧ (∀ x, ψ x ≠ ⊤) ∧
      (∀ᵐ x ∂μ(hp), ψ x ≠ ⊥) ∧ Integrable (fun x ↦ (ψ x).toReal) μ(hp) ∧
      ∀ g : FunR, (∫ x, metricTrace hp (ddC n X g) x * (ψ x).toReal ∂μ(hp)) =
        (∫ x, g x ∂ν) - ∫ x, g x * a x ∂μ(hp) := by
  have hs (k : FunR) := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp)
    k.contMDiff.continuous
  obtain ⟨u,hu⟩ := smooth_centered hp (ρ - a) (by
    change (∫ x, ρ x - a x ∂μ(hp)) = 0
    rw [integral_sub (hs ρ) (hs a), hm, sub_self])
  obtain ⟨ψ,hψ,ht,hb,hr⟩ := upper_representative P hP u u.contMDiff.continuous
  have heq : (fun x ↦ u x - 2 * (P x).toReal) =ᵐ[μ(hp)] fun x ↦ (ψ x).toReal :=
    hfin.mono fun x hx ↦ (hr x hx).symm
  refine ⟨ψ,hψ,ht,hfin.mono (fun x hx h ↦ hx ((hb x).mp h)),
    ((hs u).sub (hi.const_mul 2)).congr heq, ?_⟩
  intro g
  let D := metricTrace hp (ddC n X g)
  have hd : (∫ x, D x * (ψ x).toReal ∂μ(hp)) =
      ∫ x, u x * D x - 2 * (D x * (P x).toReal) ∂μ(hp) := by
    apply integral_congr_ae
    filter_upwards [hfin] with x hx
    rw [hr x hx]
    ring
  have hg := integral_mul_trace_ddC_comm hp u g
  simp_rw [hu] at hg
  change (∫ x, u x * D x ∂μ(hp)) = ∫ x, g x * (ρ x - a x) ∂μ(hp) at hg
  simp_rw [mul_sub] at hg
  rw [integral_sub (integrable_smooth_mul hp (hs ρ) g) (integrable_smooth_mul hp (hs a) g)] at hg
  rw [hd, integral_sub (integrable_smooth_mul hp (hs D) u)
    ((integrable_smooth_mul hp hi D).const_mul 2), hg, integral_const_mul, he g]
  ring

end KAWA.Yau
