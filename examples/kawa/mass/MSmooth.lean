module

public import MContact
public import MDetect
public import MGerm

/-! # Pointwise metric lower bounds on the smooth locus of a weak solution -/

public section
noncomputable section
namespace KAWA.Mass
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

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem coeff_continuous (e : Chart n X) (b : ↥(closedForms n X)) (v : V)
    (z : V) (hz : z ∈ e.val.target) :
    ContinuousAt (fun y ↦ b.val e y ![v,I • v]) z :=
  (ContinuousAlternatingMap.apply ℝ V ℝ ![v,I • v]).continuous.continuousAt.comp
    (b.property.2.1 e z hz).1.continuousAt

theorem lower_at_germ [ConnectedSpace X] [NeZero n] (hp : IsKahler p)
    (α : ↥(closedForms n X)) (t : ℝ) (U : FunR →ₗ[ℝ] ℝ) {ψ : X → ℝ}
    (hψ : Integrable ψ μ(hp))
    (h : ∀ k : FunR, U (metricTrace hp (ddC n X k)) =
      ∫ x, metricTrace hp (ddC n X k) x * ψ x ∂μ(hp))
    (a : X) (g : FunR) (hg : ψ =ᶠ[𝓝 a] g) (v : V)
    (hl : ∀ φ : 𝓓(domain (achart V a), ℝ), (∀ z, 0 ≤ φ z) →
      t * (∫ z, φ z * p.val (achart V a) z ![v,I • v] ∂coordHaar n) ≤
      (∫ z, φ z * α.val (achart V a) z ![v,I • v] ∂coordHaar n) +
        U (pushTest hp (achart V a) (leviTest φ v (I • v)))) :
    t * p.val (achart V a) (chartAt V a a) ![v,I • v] ≤
      α.val (achart V a) (chartAt V a a) ![v,I • v] +
        (ddC n X g).val (achart V a) (chartAt V a a) ![v,I • v] := by
  let e := achart V a
  let b := ddC n X g
  let F := fun (q : ↥(closedForms n X)) z ↦ q.val e z ![v,I • v]
  let z₀ := e.val a
  have hx : a ∈ e.val.source := mem_chart_source _ _
  have hz : z₀ ∈ e.val.target := e.val.map_source hx
  have hc : Tendsto e.val.symm (𝓝 z₀) (𝓝 a) := by
    have hc := e.val.continuousAt_symm hz
    rw [ContinuousAt, show e.val.symm z₀ = a from e.val.left_inv hx] at hc
    exact hc
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ e.val.target ∧ ψ (e.val.symm z) = g (e.val.symm z) :=
    (e.val.open_target.eventually_mem hz).and (hg.comp_tendsto hc)
  obtain ⟨s, hsub, hs, hz₀⟩ := mem_nhds_iff.mp hev
  have hsub' : s ⊆ (domain e : Set V) := fun _ hy ↦ (hsub hy).1
  have hF (q : ↥(closedForms n X)) (z : V) (hz : z ∈ domain e) : ContinuousAt (F q) z :=
    coeff_continuous e q v z hz
  apply sub_nonneg.mp
  refine positive_of_tests (coordHaar n) hs hsub'
    (f := fun z ↦ F α z + F b z - t * F p z)
    (fun z hy ↦ ((hF α z (hsub' hy)).add (hF b z (hsub' hy))).sub
      (continuousAt_const.mul (hF p z (hsub' hy)))) ?_ z₀ hz₀
  intro φ hφ hpos
  have hh := hl φ hpos
  rw [levi_of_smooth_contact hp U hψ h a φ v (I • v) g
    (fun _ hu ↦ (hsub (hφ hu)).2)] at hh
  have hi (q : ↥(closedForms n X)) := integrable_test_mul (coordHaar n) φ (F q) (hF q)
  simp_rw [mul_sub, mul_add, mul_left_comm (φ _) t]
  have hab : Integrable (fun z ↦ φ z * F α z + φ z * F b z) (coordHaar n) := (hi α).add (hi b)
  rw [integral_sub hab ((hi p).const_mul t), integral_add (hi α) (hi b),
    integral_const_mul]
  exact sub_nonneg.mpr hh

/-- A single measure works for every integrable weak solution and every open
set where that solution is smooth. No Hessian or current identity is assumed
of the function. The Hessian in the conclusion is taken from the function
itself in holomorphic coordinates. -/
theorem smooth_locus_lower [ConnectedSpace X] [NeZero n] (hp : IsKahler p)
    {t : ℝ} (hr : HasLocalRealization hp α t) :
    ∃ ν : @Measure X (borel X), IsFiniteMeasure ν ∧ ν.real univ = pair hp (metricTrace hp) α ∧
      ∀ ψ : X → ℝ, Integrable ψ μ(hp) →
      (∀ k : FunR, (∫ x, metricTrace hp (ddC n X k) x * ψ x ∂μ(hp)) =
        (∫ x, k x ∂ν) - ∫ x, k x * metricTrace hp α x ∂μ(hp)) →
      ∀ s : Set X, IsOpen s → ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ ψ s →
      ∀ a ∈ s, ∀ v : V,
        t * p.val (achart V a) (chartAt V a a) ![v,I • v] ≤
          α.val (achart V a) (chartAt V a a) ![v,I • v] +
            extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ (ψ ∘ (chartAt V a).symm) y))
              (chartAt V a a) ![v,I • v] := by
  obtain ⟨U, ν, T, hfin, hm, he, _, hcoef, hl, _, _⟩ := hr
  refine ⟨ν, hfin, hm, ?_⟩
  intro ψ hψ hweak s hs hsm a ha v
  obtain ⟨g, hg⟩ := exists_smooth_germ ψ hs hsm a ha
  have h := lower_at_germ hp α t U hψ (fun k ↦ (he k).trans (hweak k).symm) a g hg v
    (fun φ hφ ↦ (hl a φ hφ v).trans_eq (hcoef a φ v (I • v)))
  have hx := mem_chart_source V a
  have hz := (chartAt V a).map_source hx
  rw [ddC_apply g _ hz] at h
  have hc := (chartAt V a).continuousAt_symm hz
  rw [ContinuousAt, (chartAt V a).left_inv hx] at hc
  have hd : ψ ∘ (chartAt V a).symm =ᶠ[𝓝 (chartAt V a a)] g ∘ (chartAt V a).symm :=
    hg.comp_tendsto hc
  have hf := ((hd.fderiv (𝕜 := ℝ)).fun_comp (dC (Fin n))).extDeriv_eq
  refine h.trans_eq ?_
  exact congrArg (fun A : V [⋀^Fin 2]→L[ℝ] ℝ ↦ α.val (achart V a) (chartAt V a a) ![v,I • v] + A ![v,I • v]) hf.symm

end KAWA.Mass
