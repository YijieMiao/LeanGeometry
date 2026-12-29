module

public import YTrace
public import LeanGeometry.Geometry.Kahler.Pluriharmonic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Normalized Monge–Ampère equation

Compare Tosatti, arXiv:1505.02124, (1.1). The change of volume is explicit.
In the compatibility condition the common factor n! between the top wedge
power and the Riemannian measure cancels.
-/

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

variable {b : ↥(closedForms n X)}

private theorem density_trans (hp : IsKahler p) (hb : IsKahler b)
    (a : ↥(closedForms n X)) (x : X) :
    relativeDet hp b x * relativeDet hb a x = relativeDet hp a x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source V x
  rw [relativeDet_chart hp b e hx, relativeDet_chart hb a e hx, relativeDet_chart hp a e hx,
    mul_comm, div_mul_div_cancel₀ (metricMatrix_det_pos hb e (e.val.map_source hx)).ne']

private def expFun (F : FunR) : FunR :=
  ⟨fun x ↦ Real.exp (F x), (contMDiff_iff_contDiff.mpr Real.contDiff_exp).comp F.contMDiff⟩

private def logFun (ρ : FunR) (hρ : ∀ x, 0 < ρ x) : FunR :=
  ⟨fun x ↦ Real.log (ρ x), fun x ↦
    (contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_log.mpr (hρ x).ne')).comp x (ρ.contMDiff x)⟩

variable [ConnectedSpace X]

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] in
private theorem sup_attained (g : FunR) :
    IsGreatest (Set.range ⇑g) (sSup (Set.range ⇑g)) := by
  obtain ⟨x, _, hx⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty g.contMDiff.continuous.continuousOn
  have hg : IsGreatest (Set.range ⇑g) (g x) := by
    refine ⟨⟨x,rfl⟩,?_⟩
    rintro _ ⟨y,rfl⟩
    exact hx (mem_univ y)
  rwa [hg.csSup_eq]

omit [T2Space X] in
private theorem normalize (g : FunR) :
    ∃ u : FunR, sSup (Set.range ⇑u) = 0 ∧ ddC n X u = ddC n X g := by
  let c : FunR := ContMDiffMap.const (sSup (Set.range ⇑g))
  have hg := sup_attained g
  obtain ⟨x,hx⟩ := hg.1
  refine ⟨g - c, IsGreatest.csSup_eq ?_, ?_⟩
  · refine ⟨⟨x,sub_eq_zero.mpr hx⟩,?_⟩
    rintro _ ⟨y,rfl⟩
    exact sub_nonpos.mpr (hg.2 ⟨y,rfl⟩)
  · rw [map_sub, ddC_zero_of_locally_constant c (fun _ ↦ Eventually.of_forall fun _ ↦ rfl),
      sub_zero]

omit [T2Space X] in
private theorem normalized_eq (u v : FunR)
    (hu : sSup (Set.range ⇑u) = 0) (hv : sSup (Set.range ⇑v) = 0)
    (he : ddC n X u = ddC n X v) : u = v := by
  have hu' := sup_attained u
  have hv' := sup_attained v
  rw [hu] at hu'
  rw [hv] at hv'
  obtain ⟨x,hx⟩ := hu'.1
  obtain ⟨y,hy⟩ := hv'.1
  obtain ⟨c,hc⟩ := potential_unique u v he
  have h₁ : u y ≤ 0 := hu'.2 ⟨y,rfl⟩
  have h₂ : v x ≤ 0 := hv'.2 ⟨x,rfl⟩
  have h0 : c = 0 := by linarith only [hc x,hc y,hx,hy,h₁,h₂]
  exact ContMDiffMap.ext fun z ↦ by rw [hc,h0,add_zero]

/-- Equivalence of the smooth solver needed for mass concentration and
Tosatti (1.1), allowing a fixed, unrelated reference volume on the left. -/
theorem prescribed_iff_normalized (hp : IsKahler p) :
    (∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x) ↔
    (∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (F : FunR),
      (∫ x, (Real.exp (F x) - 1) ∂μ(hb)) = 0 →
      ∃! u : FunR, sSup (Set.range ⇑u) = 0 ∧ IsKahler (b + ddC n X u) ∧
        ∀ x, relativeDet hb (b + ddC n X u) x = Real.exp (F x)) := by
  have norm (b : ↥(closedForms n X)) (hb : IsKahler b) (F : FunR) :
      (∫ x, (Real.exp (F x) - 1) ∂μ(hb)) = 0 ↔
        (∫ x, Real.exp (F x) ∂μ(hb)) = ∫ _ : X, (1 : ℝ) ∂μ(hb) := by
    have hf := integrable_of_continuous_riemannianVolumeMeasure (realMetric hb)
      F.contMDiff.continuous.rexp
    have hi := integrable_of_continuous_riemannianVolumeMeasure (realMetric hb)
      (continuous_const (y := (1 : ℝ)))
    rw [integral_sub hf hi, sub_eq_zero]
  constructor
  · intro hy b hb F hF
    let ρ := expFun (volumeLogRatio (kahlerVolume b hb) (kahlerVolume p hp) + F)
    have hρ (x : X) : ρ x = relativeDet hp b x * Real.exp (F x) := by
      change Real.exp (volumeLogRatio _ _ x + F x) = _
      rw [log_ratio, Real.exp_add, Real.exp_log (det_pos hp hb x)]
    obtain ⟨q,k,hq,hc,_,he⟩ := hy b hb ρ (fun _ ↦ Real.exp_pos _)
    have he' (x : X) : relativeDet hb q x = k * Real.exp (F x) := by
      apply mul_left_cancel₀ (det_pos hp hb x).ne'
      rw [density_trans hp hb, he, hρ, mul_left_comm]
    have hk : k = 1 := by
      have hm := multiplier_eq hb hc (ρ := expFun F) (fun _ ↦ Real.exp_pos _) he'
      change k = (∫ x, relativeDet hb b x ∂μ(hb)) / ∫ x, Real.exp (F x) ∂μ(hb) at hm
      simp_rw [self_density, (norm b hb F).mp hF] at hm
      exact hm.trans (div_self (mass_positive hb continuous_const (fun _ ↦ zero_lt_one)).ne')
    obtain ⟨g,hg⟩ := (class_eq_iff n X q b).mp hc
    obtain ⟨u,hu,hd⟩ := normalize g
    have huq : b + ddC n X u = q := by rw [hd, ← hg]
    refine ⟨u, ⟨hu,huq.symm ▸ hq,fun x ↦ by rw [huq, he', hk, one_mul]⟩,?_⟩
    rintro v ⟨hv,hv',hdet⟩
    have hcv : classOf n X (b + ddC n X v) = classOf n X b :=
      (class_eq_iff n X _ _).mpr ⟨v,rfl⟩
    have hvq := metric_unique hb hv' hq (hcv.trans hc.symm)
      (fun x ↦ by rw [hdet,he',hk,one_mul])
    exact normalized_eq v u hv hu (add_left_cancel (hvq.trans huq.symm))
  · intro hy b hb ρ hρ
    have hd := mass_positive hp ρ.contMDiff.continuous hρ
    have hi : 0 < ∫ _ : X, (1 : ℝ) ∂μ(hb) := mass_positive hb continuous_const (fun _ ↦ zero_lt_one)
    let k := (∫ _ : X, (1 : ℝ) ∂μ(hb)) / ∫ x, ρ x ∂μ(hp)
    have hk : 0 < k := div_pos hi hd
    let F := volumeLogRatio (kahlerVolume p hp) (kahlerVolume b hb) +
      logFun (k • ρ) (fun x ↦ mul_pos hk (hρ x))
    have hF (x : X) : Real.exp (F x) = relativeDet hb p x * (k * ρ x) := by
      change Real.exp (volumeLogRatio _ _ x + Real.log (k * ρ x)) = _
      rw [log_ratio, Real.exp_add, Real.exp_log (det_pos hb hp x), Real.exp_log (mul_pos hk (hρ x))]
    have hn : (∫ x, (Real.exp (F x) - 1) ∂μ(hb)) = 0 := by
      apply (norm b hb F).mpr
      simp_rw [hF]
      have hchange : (∫ x, k * ρ x ∂μ(hp)) = ∫ x, relativeDet hb p x * (k * ρ x) ∂μ(hb) :=
        integral_realMetric_eq_integral_det_ratio hb hp (fun x ↦ k * ρ x)
      rw [← hchange, integral_const_mul]
      exact div_mul_cancel₀ _ hd.ne'
    obtain ⟨u,⟨_,hu,he⟩,_⟩ := hy b hb F hn
    refine ⟨_,k,hu,(class_eq_iff n X _ _).mpr ⟨u,rfl⟩,hk,fun x ↦ ?_⟩
    rw [← density_trans hp hb, he, hF, ← mul_assoc, density_trans hp hb, self_density, one_mul]

end KAWA.Yau
