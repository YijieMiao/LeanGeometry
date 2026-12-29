module

public import SectionWeightedLog
public import SectionPoleIntegrable
public import SectionBoundedScalar
public import LeanGeometry.KahlerRicciFlow.SingularApplication
public import SectionWeightedObstruction
public import SectionSurfaceNull
public import LeanGeometry.KahlerRicciFlow.WeightedBarrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The weighted implication in KAWA p. 34 fails for the actual blowup

Every initial Kähler metric in Example 4.2 gives the same obstruction.
There are smooth nef approximants as required in the proof, yet for ν ≥ 2
no smooth function satisfies either claimed estimate.
-/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter IsManifold Matrix
open scoped ContDiff Manifold Topology ENNReal ComplexOrder MatrixOrder
local notation "V" => (Fin 2 → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ,V), Surface; 𝓘(ℝ,ℝ), ℝ⟯
variable {p q : ↥(closedForms 2 Surface)} {s ν : ℝ}
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open MeasureTheory
private local instance : MeasurableSpace Surface := borel Surface

theorem poleLog_integrable (hp : IsKahler p) (Θ : PositiveVolume 2 Surface) (hs : 0 < s) :
    Integrable (fun x ↦ (poleLog s x).unbotD 0) (positiveVolumeMeasure hp Θ) ∧
    ∀ᵐ x ∂positiveVolumeMeasure hp Θ, poleLog s x ≠ ⊥ := by
  rw [poleLog_unbot]
  refine ⟨poleWeight_log_integrable hp Θ hs,?_⟩
  filter_upwards [poleWeight_ae_pos hp Θ hs] with x hx
  rw [← singularExp_pos_iff,singularExp_poleLog hs]
  exact hx

/-- Both printed estimates fail with the same noncollapsed solution,
the same normalized pole, and the same strictly positive barrier constant. -/
theorem weighted_example_4_2 (hp : IsKahler p) (hc : classOf 2 Surface p = (4 : ℝ) • a - b) :
    let T := 1 / (2 * Real.pi)
    let s := (4 * Real.pi)⁻¹
    let α := (2*s) • ambientForm
    let ψ := poleLog s
    let U := (surfaceNullLocus α)ᶜ
    0 < T ∧ 0 < s ∧ flowTime p = ENNReal.ofReal T ∧
    classOf 2 Surface α = a ∧ topPowerIntegral hp α = 1 ∧
    IsNefAndBig hp (classOf 2 Surface α) ∧ surfaceNullLocus α = range exceptional ∧
    UpperSemicontinuous ψ ∧ (∀ x, ψ x ≤ 0) ∧
    (∀ x, ψ x = ⊥ ↔ x ∈ surfaceNullLocus α) ∧
    (∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x) ∧
    (∀ Θ : PositiveVolume 2 Surface,
      Integrable (fun x ↦ (ψ x).unbotD 0) (positiveVolumeMeasure hp Θ) ∧
      ∀ᵐ x ∂positiveVolumeMeasure hp Θ, ψ x ≠ ⊥) ∧
    ∃ (w : ℝ → ↥(closedForms 2 Surface)) (χ : ↥(closedForms 2 Surface))
      (Ω : PositiveVolume 2 Surface) (ε : ℝ),
      IsForwardMaximal p w (ENNReal.ofReal T) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hp w t) ∧
      ricciVolume Ω = -χ ∧ p + T • χ = α ∧ 0 < ε ∧
      (∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∈ U →
        ε • metricMatrix p e z ≤ metricMatrix α e z +
          leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z)) ∧
      (∀ ν : ℝ, 0 < ν →
        let μ := min 1 ν
        ∃ ρ : FunR, IsKahler (α + ddC 2 Surface ρ + (μ * ε) • p) ∧
          let f := fun y ↦ μ * (ψ y).unbotD 0 + (1 - μ) * ρ y
          (∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∈ U →
            (μ^2 * ε) • metricMatrix p e z ≤ metricMatrix α e z +
              leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z)) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (T - δ) (T + δ),
            ∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∈ U →
              (μ^2 * ε / 2) • metricMatrix p e z ≤ metricMatrix (p + t • χ) e z +
                leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z)) ∧
      (∃ φ : ℝ → FunR, SmoothScalarFamily (n := 2) (fun y : Surface × ℝ ↦ φ y.2 y.1) T ∧
        φ 0 = 0 ∧
        (∀ t ∈ Ico 0 T, w t = p + t • χ + ddC 2 Surface (φ t) ∧
          IsKahler (p + t • χ + ddC 2 Surface (φ t)) ∧
          ∀ x : Surface, HasDerivWithinAt (fun r ↦ φ r x)
            (kahlerLog (p + t • χ + ddC 2 Surface (φ t)) Ω x) (Ico 0 T) t) ∧
        ∀ ν : ℝ, 0 < ν → ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ x ∈ U,
          ν * (ψ x).unbotD 0 - C ≤ φ t x) ∧
      ∀ ν : ℝ, 2 ≤ ν →
        (∃ ρ : FunR, IsKahler (α + ddC 2 Surface ρ + (ν * ε) • p)) ∧
        ∀ ρ : FunR,
          let f := fun y ↦ ν * (ψ y).unbotD 0 + (1 - ν) * ρ y
          (¬ ∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∈ U →
            (ν^2 * ε) • metricMatrix p e z ≤ metricMatrix α e z +
              leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z)) ∧
          ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (T - δ) (T + δ),
            ∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∈ U →
              (ν^2 * ε / 2) • metricMatrix p e z ≤ metricMatrix (p + t • χ) e z +
                leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z) := by
  intro T s α ψ U
  have hs : 0 < s := by unfold s; positivity
  have he : α = (2 * Real.pi)⁻¹ • ambientForm := by
    unfold α s
    rw [show 2 * (4 * Real.pi)⁻¹ = (2 * Real.pi)⁻¹ by field_simp; norm_num]
  obtain ⟨ha,hn,_⟩ := null_a
  rw [← he] at ha hn
  obtain ⟨hT,ht,hrep,_,hsq,hbig,_,w,hw,_,hvol,_⟩ := example_4_2_flow p hp hc
  have ha' := ha.trans hrep.symm
  obtain ⟨χ,Ω,hΩ,hχ⟩ := background_for_representative hp hT
    (ha'.trans (finite_representative_class hp T))
  obtain ⟨ε,hε,hbar⟩ := exceptional_barrier p hs
  have hnef : IsNefAndBig hp (classOf 2 Surface α) := ha.symm ▸ hbig
  have hU : U = (range exceptional)ᶜ := by unfold U; rw [hn]
  have hU' (x : Surface) : x ∈ U ↔ ψ x ≠ ⊥ := by
    rw [hU]
    exact (not_congr (poleLog_bot_iff hs x)).symm
  have hb (e : Chart 2 Surface) (z : V) (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ U) :
      ε • metricMatrix p e z ≤ metricMatrix α e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z) := by
    rw [hU] at hx
    rw [show (fun y ↦ (ψ y).unbotD 0) = _ from poleLog_unbot s]
    exact hbar e z hz ((poleWeight_pos_iff hs _).mpr hx)
  refine ⟨hT,hs,ht,ha,(topPowerIntegral_eq_of_class_eq hp ha').trans hsq,hnef,hn,
    poleLog_usc hs,poleLog_nonpos hs,fun x ↦ by rw [hn]; exact poleLog_bot_iff hs x,
    poleLog_regular hs,fun Θ ↦ poleLog_integrable hp Θ hs,w,χ,Ω,ε,hw,hvol,hΩ,hχ,hε,hb,?_,?_,?_⟩
  · intro ν hν
    have h := hnef.1
    rw [← hχ] at hb h ⊢
    obtain ⟨ρ,hρ,_,h₀,hδ⟩ := weighted_barrier_of_nef hp h hε
      (ψ := fun y ↦ (ψ y).unbotD 0) (U := U)
      (fun x hx ↦ (poleLog_regular hs x ((hU' x).mp hx)).2) hb hν
    exact ⟨ρ,hρ,h₀,hδ⟩
  · obtain ⟨φ,hf,hi,heq⟩ := (finite_flow_iff_affine_scalar hT Ω hΩ).mp (hw.2.1 _ hT le_rfl)
    refine ⟨φ,hf,hi,heq,?_⟩
    intro ν hν
    rw [← hχ] at hb
    obtain ⟨C,hC,hl⟩ := scalar_singular_potential hT hp Ω hΩ ψ (poleLog_usc hs)
      (poleLog_regular hs) hε (fun e z hz hx ↦ hb e z hz ((hU' _).mpr hx)) ν hν
    refine ⟨C,hC,?_⟩
    intro t ht' x hx
    apply hl φ hf hi (fun r hr ↦ (heq r hr).2) t ht' x
    obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp ((hU' x).mp hx)
    rw [← hr,WithBot.unbotD_coe]
  intro ν hν
  have hν' : 0 < ν := zero_lt_two.trans_le hν
  refine ⟨(nef_iff 2 Surface p α hp).mp hnef.1 _ (mul_pos hν' hε),?_⟩
  intro ρ f
  have hf : f = (fun y ↦ ν * Real.log (poleWeight s y) + (1 - ν) * ρ y) := by
    funext y
    exact congrArg (fun t ↦ ν * t + (1 - ν) * ρ y) (congrFun (poleLog_unbot s) y)
  rw [hf,hU]
  have hd := mul_pos (sq_pos_of_pos hν') hε
  refine ⟨weighted_pole_obstruction hp hs hν ρ hd,?_⟩
  rintro ⟨δ,hδ,h⟩
  have h0 := h T ⟨sub_le_self T hδ.le,le_add_of_nonneg_right hδ.le⟩
  rw [hχ] at h0
  exact weighted_pole_obstruction hp hs hν ρ (half_pos hd) h0

end KAWA.Ruled
