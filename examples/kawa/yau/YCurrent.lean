module

public import MSmooth
public import YBot

/-! # One global upper semicontinuous potential for the entire current -/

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

open scoped Distributions
open Complex
local notation "W" => (V [⋀^Fin 2]→L[ℝ] ℝ)

/-- A single global potential, its trace measure and all coordinate currents.
The Hessian inequality is distributional everywhere and pointwise wherever
the real representative is smooth. No pole set is specified. -/
@[expose] def RepresentsCurrent (hp : IsKahler p) (α : ↥(closedForms n X)) (t : ℝ)
    (ψ : X → WithBot ℝ) : Prop :=
  ∃ (ν : @Measure X (borel X))
    (T : ∀ a : X, LocalRegularization.PositiveCurrent (domain (achart V a)) (imag n)),
    UpperSemicontinuous ψ ∧ (∀ᵐ x ∂μ(hp), ψ x ≠ ⊥) ∧
    Integrable (fun x ↦ (ψ x).unbotD 0) μ(hp) ∧
    IsFiniteMeasure ν ∧ ν.real univ = pair hp (metricTrace hp) α ∧
    (∀ g : FunR, (∫ x, metricTrace hp (ddC n X g) x * (ψ x).unbotD 0 ∂μ(hp)) =
      (∫ x, g x ∂ν) - ∫ x, g x * metricTrace hp α x ∂μ(hp)) ∧
    (∀ s : Set X, IsOpen s → ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (fun x ↦ (ψ x).unbotD 0) s →
      ∀ a ∈ s, ∀ v : V,
        t * p.val (achart V a) (chartAt V a a) ![v,I • v] ≤
          α.val (achart V a) (chartAt V a a) ![v,I • v] +
            extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ ((fun x ↦ (ψ x).unbotD 0) ∘ (chartAt V a).symm) y))
              (chartAt V a a) ![v,I • v]) ∧
    (∀ a, (T a).IsClosed) ∧
    (∀ (a : X) (φ : 𝓓(domain (achart V a), ℝ)) (v w : V),
      (T a).act φ ![v,w] = (∫ z, φ z * α.val (achart V a) z ![v,w] ∂coordHaar n) +
        (∫ x, pushTest hp (achart V a) (leviTest φ v w) x * (ψ x).unbotD 0 ∂μ(hp))) ∧
    (∀ (a : X) (φ : 𝓓(domain (achart V a), ℝ)), (∀ z, 0 ≤ φ z) → ∀ v : V,
      t * (∫ z, φ z * p.val (achart V a) z ![v, I • v] ∂coordHaar n) ≤
        (T a).act φ ![v, I • v]) ∧
    (∀ (a b : X) (φ : 𝓓(domain (achart V a), ℝ))
        (h : ∀ z ∈ tsupport φ, (achart V a).val.symm z ∈ (achart V b).val.source)
        (B : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (v w : V),
      (T a).act φ ![v,w] = ∑ i, ∑ j, (T b).act
        (changeTest hp (achart V a) (achart V b) φ h (B.coord i) (B.coord j) v w) ![B i,B j]) ∧
    ∀ (a : X) (K : Set V), IsCompact K → K ⊆ (achart V a).val.target →
      ∃ F : ℕ → V → W,
        (∀ i, ∀ z ∈ (achart V a).val.target, ContDiffAt ℝ ∞ (F i) z) ∧
        (∀ i, ∀ z ∈ (achart V a).val.target, ∀ v w, F i z ![I • v, I • w] = F i z ![v,w]) ∧
        (∀ i, ∀ z ∈ K, extDeriv (F i) z = 0) ∧
        (∀ i, ∀ z ∈ (achart V a).val.target, ∀ v,
          t * p.val (achart V a) z ![v, I • v] ≤ F i z ![v, I • v]) ∧
        ∀ φ : 𝓓(domain (achart V a), ℝ), tsupport φ ⊆ K → ∀ v : Fin 2 → V,
          Tendsto (fun i ↦ ∫ z, φ z * F i z v ∂coordHaar n) atTop (𝓝 ((T a).act φ v))

@[expose] def HasGlobalPotential (hp : IsKahler p) (α : ↥(closedForms n X)) (t : ℝ) : Prop :=
  ∃ ψ : X → WithBot ℝ, RepresentsCurrent hp α t ψ

/-- Identify all mixed components and the classical lower bound simultaneously. -/
theorem identify_potential [NeZero n] [ConnectedSpace X] (hp : IsKahler p)
    {t : ℝ} (hr : HasLocalRealization hp α t)
    (sol : ∀ ν : @Measure X (borel X), IsFiniteMeasure ν →
      ν.real univ = pair hp (metricTrace hp) α →
      ∃ ψ : X → EReal, UpperSemicontinuous ψ ∧ (∀ x, ψ x ≠ ⊤) ∧
        (∀ᵐ x ∂μ(hp), ψ x ≠ ⊥) ∧ Integrable (fun x ↦ (ψ x).toReal) μ(hp) ∧
        ∀ g : FunR, (∫ x, metricTrace hp (ddC n X g) x * (ψ x).toReal ∂μ(hp)) =
          (∫ x, g x ∂ν) - ∫ x, g x * metricTrace hp α x ∂μ(hp)) :
    HasGlobalPotential hp α t := by
  obtain ⟨U,ν,T,hfin,hm,he,hclosed,hcoef,hl,ho,hreg⟩ := hr
  obtain ⟨φ,hφ,ht,hf,hi,hw⟩ := sol ν hfin hm
  obtain ⟨ψ,husc,hbot,hreal⟩ := to_withBot hφ ht
  have hψ : Integrable (fun x ↦ (ψ x).unbotD 0) μ(hp) := by simp_rw [hreal]; exact hi
  have hweak : ∀ g : FunR, (∫ x, metricTrace hp (ddC n X g) x * (ψ x).unbotD 0 ∂μ(hp)) =
      (∫ x, g x ∂ν) - ∫ x, g x * metricTrace hp α x ∂μ(hp) := by simp_rw [hreal]; exact hw
  refine ⟨ψ,ν,T,husc,hf.mono (fun x hx ↦ mt (hbot x).mp hx),hψ,hfin,hm,hweak,
    ?_,hclosed,?_,hl,ho,hreg⟩
  · intro s hs hsm a ha v
    obtain ⟨g, hg⟩ := exists_smooth_germ (fun x ↦ (ψ x).unbotD 0) hs hsm a ha
    have h := lower_at_germ hp α t U hψ (fun k ↦ (he k).trans (hweak k).symm) a g hg v
      (fun φ hφ ↦ (hl a φ hφ v).trans_eq (hcoef a φ v (I • v)))
    have hx := mem_chart_source V a
    have hz := (chartAt V a).map_source hx
    rw [ddC_apply g _ hz] at h
    have hc := (chartAt V a).continuousAt_symm hz
    rw [ContinuousAt, (chartAt V a).left_inv hx] at hc
    have hd : (fun x ↦ (ψ x).unbotD 0) ∘ (chartAt V a).symm =ᶠ[𝓝 (chartAt V a a)] g ∘ (chartAt V a).symm :=
      hg.comp_tendsto hc
    have hf := ((hd.fderiv (𝕜 := ℝ)).fun_comp (dC (Fin n))).extDeriv_eq
    refine h.trans_eq ?_
    exact congrArg (fun A : V [⋀^Fin 2]→L[ℝ] ℝ ↦ α.val (achart V a) (chartAt V a a) ![v,I • v] + A ![v,I • v]) hf.symm
  · intro a φ v w
    rw [hcoef, levi_pairing_of_trace hp U hψ (fun g ↦ (he g).trans (hweak g).symm)]

end KAWA.Yau
