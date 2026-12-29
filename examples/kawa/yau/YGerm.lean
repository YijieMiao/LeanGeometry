module

public import YCurrent
public import CTBarrier

/-! # From distributional lower bounds to upper tests at regular points -/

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

open Complex KAWA.CT

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem psd (b : ↥(closedForms n X)) (e : Chart n X) {z : V}
    (hz : z ∈ e.val.target) (h : ∀ v : V, 0 ≤ b.val e z ![v,I • v]) :
    (metricMatrix b e z).PosSemidef := by
  have hA := metricMatrix_isHermitian b e hz
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hA, fun v ↦ ?_⟩
  have hv := h v
  rw [metricMatrix_eval b e hz, mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im] at hv
  refine Complex.nonneg_iff.mpr ⟨by linarith only [hv], ?_⟩
  exact (Complex.conj_eq_iff_im.mp (star_hermitian_pairing hA v v)).symm

omit [T2Space X] [CompactSpace X] in
/-- The classical bound in a single preferred chart suffices to obtain the
upper test inequality in every chart of contact. -/
theorem upper_at_smooth_germ (p α : ↥(closedForms n X)) (t : ℝ)
    (ψ : X → WithBot ℝ) (x : X) (g : FunR)
    (hg : ∀ᶠ y in 𝓝 x, ψ y = ↑(g y))
    (hl : ∀ v : V, t * p.val (achart V x) (chartAt V x x) ![v,I • v] ≤
      α.val (achart V x) (chartAt V x x) ![v,I • v] +
        (ddC n X g).val (achart V x) (chartAt V x x) ![v,I • v]) :
    UpperLeviAt p α t ψ x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source V x
  have hz := e.val.map_source hx
  apply UpperLeviAt.of_chart e hx ((smooth_in_chart g e hz).of_le (by simp))
  · have h := (e.val.continuousAt_symm hz).tendsto
    rw [e.val.left_inv hx] at h
    exact h.eventually hg
  · have h : (metricMatrix ((α + ddC n X g) + (-t) • p) e (e.val x)).PosSemidef := by
      refine psd _ e hz fun v ↦ ?_
      change 0 ≤ α.val e (e.val x) ![v,I • v] + (ddC n X g).val e (e.val x) ![v,I • v] +
        -t * p.val e (e.val x) ![v,I • v]
      rw [neg_mul, ← sub_eq_add_neg]
      exact sub_nonneg.mpr (hl v)
    rw [metricMatrix_add, metricMatrix_smul, neg_smul, ← sub_eq_add_neg,
      metricMatrix_add,metricMatrix_ddC g e hz] at h
    exact Matrix.le_iff.mpr h


variable {t : ℝ} {ψ : X → WithBot ℝ}

/-- A local smooth representative suffices. The lower bound comes from the
current and is transported to arbitrary holomorphic coordinates. -/
theorem RepresentsCurrent.upper_of_germ {hp : IsKahler p} (h : RepresentsCurrent hp α t ψ)
    (x : X) (g : FunR) (hg : ∀ᶠ y in 𝓝 x, ψ y = ↑(g y)) :
    UpperLeviAt p α t ψ x := by
  obtain ⟨_,_,_,_,_,_,_,_,hl,_⟩ := h
  obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp hg
  let f := fun y ↦ (ψ y).unbotD 0
  have he : EqOn f g s := fun y hy ↦ by
    change (ψ y).unbotD 0 = g y
    rw [show ψ y = ↑(g y) from hs hy, WithBot.unbotD_coe]
  have hsmooth : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ f s := g.contMDiff.contMDiffOn.congr he
  apply upper_at_smooth_germ p α t ψ x g hg
  intro v
  have hx' := mem_chart_source V x
  have hz := (chartAt V x).map_source hx'
  have hc := (chartAt V x).continuousAt_symm hz
  rw [ContinuousAt, (chartAt V x).left_inv hx'] at hc
  have hd : f ∘ (chartAt V x).symm =ᶠ[𝓝 (chartAt V x x)] g ∘ (chartAt V x).symm :=
    (he.eventuallyEq_of_mem (ho.mem_nhds hx)).comp_tendsto hc
  have hf := ((hd.fderiv (𝕜 := ℝ)).fun_comp (dC (Fin n))).extDeriv_eq
  rw [ddC_apply g _ hz]
  refine (hl s ho hsmooth x hx v).trans_eq ?_
  exact congrArg (fun A : V [⋀^Fin 2]→L[ℝ] ℝ ↦
    α.val (achart V x) (chartAt V x x) ![v,I • v] + A ![v,I • v]) hf

/-- If the representative has logarithmic models, the upper test condition
requires no further differential inequality, including at its poles. -/
theorem RepresentsCurrent.upper_of_log {hp : IsKahler p} (h : RepresentsCurrent hp α t ψ)
    (hm : ∀ x, LogModelAt n ψ x) : ∀ x, UpperLeviAt p α t ψ x := by
  intro x
  by_cases hx : ψ x = ⊥
  · exact UpperLeviAt.of_bot hx
  have hn := (hm x).weak.continuousAt.eventually_ne hx
  obtain ⟨g,hg⟩ := extend_smooth_germ (a := fun y ↦ (ψ y).unbotD 0)
    (hn.mono fun y hy ↦ (hm y).smooth hy)
  apply h.upper_of_germ x g
  filter_upwards [hg,hn] with y he hy
  obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp hy
  rw [he, ← hr, WithBot.unbotD_coe]

end KAWA.Yau
