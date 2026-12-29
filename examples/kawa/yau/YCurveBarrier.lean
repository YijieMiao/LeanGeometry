module

public import YCurve
public import RNull
public import RSelf
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # KAWA Theorem 4.9 on compact connected Kähler curves

Every positive-dimensional irreducible analytic subset with a regular
patch fills the curve. We prove this by the open mapping theorem in a
local parameter. A Poisson equation then supplies a globally smooth
barrier for *any* closed real (1,1)-form of positive integral.
-/

public section
noncomputable section
namespace KAWA.Yau
open KAWA.CT KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix IsManifold
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder

set_option maxHeartbeats 2200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω X]
local notation "V" => (Fin 1 → ℂ)
local notation "J" => 𝓘(ℂ, V)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin 1 → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

private theorem curve_patch_open {S : Set X} (P : RegularPatch (n := 1) 1 S)
    {z : V} (hz : z ∈ P.U) : S ∈ 𝓝 (P.g z) := by
  let e := chartAt V (P.g z)
  have hx : P.g z ∈ e.source := mem_chart_source V _
  let j : ℂ → V := fun t _ ↦ t
  have hj (t : ℂ) : DifferentiableAt ℂ j t :=
    differentiableAt_pi.mpr fun _ ↦ differentiableAt_id
  have hjz : j (z 0) = z := by
    ext i
    rw [show i = 0 from Subsingleton.elim _ _]
  let a := z 0
  let f : ℂ → ℂ := fun t ↦ e (P.g (j t)) 0
  have hU : ∀ᶠ t in 𝓝 a, j t ∈ P.U ∧ P.g (j t) ∈ e.source := by
    have ht : Tendsto j (𝓝 a) (𝓝 z) := hjz ▸ (hj a).continuousAt
    exact ht.eventually ((P.open_U.eventually_mem hz).and
      ((P.hol _ hz).continuousAt.eventually (e.open_source.eventually_mem hx)))
  have ha : AnalyticAt ℂ f a := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [hU] with t ht
    have he := (mdifferentiable_chart (I := J) (P.g z)).mdifferentiableAt ht.2
    have h := (he.comp _ (P.hol _ ht.1)).comp t (hj t).mdifferentiableAt
    exact (differentiableAt_pi.mp (mdifferentiableAt_iff_differentiableAt.mp h)) 0
  have heinj (x y : X) (h : x ∈ e.source) (h' : y ∈ e.source)
      (hh : e x 0 = e y 0) : x = y := by
    apply e.injOn h h'
    funext i
    rwa [show i = 0 from Subsingleton.elim _ _]
  have hfa : f a = e (P.g z) 0 := by simp only [f,a,hjz]
  rcases ha.eventually_constant_or_nhds_le_map_nhds with hc | ho
  · have ho : ∀ᶠ t in 𝓝[≠] a, j t ∈ P.U ∧ P.g (j t) ∈ e.source :=
      hU.filter_mono nhdsWithin_le_nhds
    obtain ⟨t,ht,ht',hne⟩ := (ho.and ((hc.filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin)).exists
    have he := heinj _ _ ht.2 hx (ht'.trans hfa)
    have hv : j t = z := (P.inverse ht.1).symm.trans ((congrArg P.r he).trans (P.inverse hz))
    exact (hne (congrFun hv 0)).elim
  · have hf : f '' {t | j t ∈ P.U ∧ P.g (j t) ∈ e.source} ∈ 𝓝 (f a) :=
      ho (image_mem_map hU)
    rw [hfa] at hf
    have ht : ContinuousAt (fun y ↦ e y 0) (P.g z) :=
      (continuous_apply 0).continuousAt.comp (e.continuousAt hx)
    filter_upwards [ht.preimage_mem_nhds hf, e.open_source.mem_nhds hx] with y hy hy'
    obtain ⟨t,ht',he⟩ := hy
    have hyz := heinj _ _ ht'.2 hy' he
    exact hyz ▸ (patch_mem P ht'.1).1.1

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {p α : ↥(closedForms 1 X)}

/-- There is no vanishing regular integral on a positive-dimensional
irreducible analytic subset when the total area is positive. -/
theorem curve_integralNull_empty (hp : IsKahler p) (hv : 0 < topPowerIntegral hp α) :
    integralNull α = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨m,S,hm,hS,⟨y,hy,hy'⟩,_,hz⟩
  obtain ⟨P,hP⟩ := mem_iUnion.mp hy'
  obtain ⟨z,hz',rfl⟩ := (show y ∈ P.g '' P.U by rw [P.image]; exact ⟨hy,hP⟩)
  have hdim : m ≤ 1 := by
    let L : (Fin m → ℂ) →L[ℂ] V := mfderiv 𝓘(ℂ,Fin m → ℂ) J P.g z
    have h : Module.finrank ℂ (Fin m → ℂ) ≤ Module.finrank ℂ V :=
      LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) (patch_immersion P hz')
    simpa using h
  have h1 : m = 1 := le_antisymm hdim hm
  subst m
  have htop : S = univ := by
    by_contra hn
    have hi := mem_interior_iff_mem_nhds.mpr (curve_patch_open P hz')
    rw [interior_eq_empty_of_analytic hS.1 hn] at hi
    exact hi
  subst S
  rw [regularIntegral_self hp] at hz
  exact hv.ne' hz

attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel 1) X (realMetric h)

/-- On a compact connected curve every closed real (1,1)-form of positive
integral admits a smooth Kähler representative with a uniform positive
lower bound. No semipositivity of the given representative is required. -/
theorem curve_positive (hp : IsKahler p) (hv : 0 < topPowerIntegral hp α) :
    ∃ (u : FunR) (ε : ℝ), 0 < ε ∧ (∀ x, u x ≤ 0) ∧ IsKahler (α + ddC 1 X u) ∧
      IsKahler (α + ddC 1 X u + (-ε) • p) := by
  obtain ⟨g,c,h⟩ := exists_trace_ddC_add_const hp (metricTrace hp α)
  have hc : 0 < c := by
    let : IsFiniteMeasure μ(hp) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
    have hi := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp)
      (metricTrace hp (ddC 1 X g)).contMDiff.continuous
    unfold topPowerIntegral at hv
    simp_rw [curve_relativeDet, h] at hv
    change 0 < ((1:ℕ).factorial : ℝ) *
      (∫ x, metricTrace hp (ddC 1 X g) x + c * 1 ∂μ(hp)) at hv
    simp_rw [mul_one] at hv
    rw [integral_add hi (integrable_const c), integral_metricTrace_exact hp (isExactForm_ddC g),
      zero_add, integral_const, smul_eq_mul] at hv
    exact pos_of_mul_pos_right (pos_of_mul_pos_right hv (factorial_pos_real 1).le)
      measureReal_nonneg
  obtain ⟨x,_,hx⟩ :=
    isCompact_univ.exists_isMinOn univ_nonempty g.contMDiff.continuous.continuousOn
  let k : FunR := ContMDiffMap.const (g x)
  let u := k - g
  have hu (y : X) : metricTrace hp (α + ddC 1 X u) y = c := by
    dsimp only [u]
    rw [map_sub, ddC_zero_of_locally_constant k (fun _ ↦ Eventually.of_forall fun _ ↦ rfl),
      zero_sub, map_add, map_neg, h]
    change metricTrace hp (ddC 1 X g) y + c * 1 + -metricTrace hp (ddC 1 X g) y = c
    ring
  refine ⟨u,c/2,half_pos hc,fun y ↦ sub_nonpos.mpr (hx (mem_univ y)),
    curve_kahler_of_trace hp _ (fun y ↦ by rw [hu]; exact hc),curve_kahler_of_trace hp _ ?_⟩
  intro y
  have ht : metricTrace hp p y = 1 := by simpa using metricTrace_self hp y
  rw [map_add,map_smul]
  change 0 < metricTrace hp (α + ddC 1 X u) y + -(c/2) * metricTrace hp p y
  rw [hu,ht]
  linarith only [hc]

/-- KAWA, Theorem 4.9 (p. 31), including the stated nonpositive
normalization. On curves positivity of the area alone suffices. -/
theorem curve_barrier (hp : IsKahler p) (hv : 0 < topPowerIntegral hp α) :
    ∃ (ψ : X → WithBot ℝ) (ε : ℝ), 0 < ε ∧ (∀ x, ψ x ≤ 0) ∧
      {x | ψ x = ⊥} = integralNull α ∧ UpperSemicontinuous ψ ∧
      (∀ Ω : PositiveVolume 1 X,
        Integrable (fun x ↦ (ψ x).unbotD 0) (positiveVolumeMeasure hp Ω) ∧
        ∀ᵐ x ∂positiveVolumeMeasure hp Ω, ψ x ≠ ⊥) ∧
      (∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
        ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x) ∧
      ∀ (e : Chart 1 X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
        ε • metricMatrix p e z ≤ metricMatrix α e z +
          leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z) := by
  obtain ⟨u,ε,hε,hu,_,hq⟩ := curve_positive hp hv
  let ψ : X → WithBot ℝ := fun x ↦ ↑(u x)
  have hm (x : X) : LogModelAt 1 ψ x := by
    refine ⟨1,one_pos,1,one_pos,fun _ _ ↦ 1,⇑u,Eventually.of_forall fun y ↦
      ⟨fun _ ↦ contMDiffAt_const,u.contMDiff y,?_⟩⟩
    simp [ψ,poleLog,squareSum]
  have hl : ∀ x, UpperLeviAt p α ε ψ x := by
    apply (upperLevi_iff hm).mpr
    intro e z hz _
    have h := (metricMatrix_posDef hq e hz).posSemidef.nonneg
    rw [metricMatrix_add, metricMatrix_add, metricMatrix_smul, neg_smul,
      ← sub_eq_add_neg, sub_nonneg, metricMatrix_ddC u e hz] at h
    exact h
  have hd : Dense {x | ψ x ≠ ⊥} := by simp [ψ]
  have he : {x | ψ x = ⊥} = integralNull α := by
    rw [curve_integralNull_empty hp hv]
    simp [ψ]
  exact ⟨ψ,ε,hε,fun x ↦ WithBot.coe_le_coe.mpr (hu x),he,
    (log_barrier_properties hp hm hd hl).2⟩

end KAWA.Yau
