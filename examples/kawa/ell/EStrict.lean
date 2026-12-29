module

public import YRegular
public import ERealizeSmooth
import CTRegularComplex
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Global smoothing with a lower bound on the trace

Local positive approximations control the trace of the limit. The smooth
global potentials are obtained by smoothing the residual trace measure.
A trace bound alone does not imply a lower bound on the full form. -/

public section
noncomputable section
namespace KAWA.Elliptic
open KAWA.Yau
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

private def fiberMatrix (A : W) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    ((A ![Pi.single i 1, I • Pi.single j 1] / 2 : ℝ) : ℂ) +
    ((A ![Pi.single i 1, Pi.single j 1] / 2 : ℝ) : ℂ) * I

private theorem lower_pair (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (A : W) (hJ : ∀ v w, A ![I • v,I • w] = A ![v,w]) (t : ℝ)
    (h : ∀ v, t * p.val e z ![v,I • v] ≤ A ![v,I • v]) (hp : IsKahler p) :
    (n : ℝ) * t ≤ ((metricMatrix p e z)⁻¹ * fiberMatrix A).trace.re := by
  obtain ⟨B,hB,he⟩ := LocalRegularization.exists_hermitian_matrix A hJ
  have hmat : fiberMatrix A = B := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [fiberMatrix, Matrix.of_apply, he, mulVec_smul, dotProduct_smul, smul_eq_mul,
      I_mul_im, Pi.star_single, star_one, single_dotProduct, one_mul, mulVec_single_one,
      mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
    exact Complex.re_add_im _
  rw [hmat]
  have hh : (B - t • metricMatrix p e z).IsHermitian :=
    hB.sub ((metricMatrix_isHermitian p e hz).smul (star_trivial t))
  have hs : (B - t • metricMatrix p e z).PosSemidef := by
    apply posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨hh, fun v ↦ Complex.nonneg_iff.mpr
      ⟨?_, (Complex.conj_eq_iff_im.mp (star_hermitian_pairing hh v v)).symm⟩⟩
    have ht := h v
    rw [metricMatrix_eval p e hz, he, mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im,
      mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im] at ht
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
      Complex.smul_re, smul_eq_mul]
    linarith
  obtain ⟨R,hR,hr⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp
    (metricMatrix_posDef hp e hz).inv.isStrictlyPositive
  have hl := (hR.posSemidef_star_left_conjugate_iff.mpr hs).trace_nonneg
  rw [trace_mul_cycle (star R), ← hr, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (metricMatrix_posDef hp e hz).det_pos.ne'),
    trace_sub, trace_smul, trace_one, Fintype.card_fin] at hl
  have hr' := (Complex.nonneg_iff.mp hl).1
  rw [Complex.sub_re, Complex.smul_re, smul_eq_mul, Complex.natCast_re] at hr'
  exact (mul_comm _ _).trans_le (sub_nonneg.mp hr')


section Limits

variable {F : ℕ → (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)} {G : ℝ → (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)}

/-- A scalar contraction whose integrals against two approximations
converge to the same value. The weight is part of the contraction. -/
private def Matches (F : ℕ → V → W) (G : ℝ → V → W) (f : V → W → ℝ) : Prop :=
  (∀ i, Integrable (fun z ↦ f z (F i z)) (coordHaar n)) ∧
  (∀ s, Integrable (fun z ↦ f z (G s z)) (coordHaar n)) ∧
  ∃ c : ℝ, Tendsto (fun i ↦ ∫ z, f z (F i z) ∂coordHaar n) atTop (𝓝 c) ∧
    Tendsto (fun s ↦ ∫ z, f z (G s z) ∂coordHaar n) (𝓝[>] 0) (𝓝 c)

private theorem Matches.sub {f g : V → W → ℝ}
    (hf : Matches F G f) (hg : Matches F G g) :
    Matches F G (fun z A ↦ f z A - g z A) := by
  obtain ⟨hf,hg',c,hc,hc'⟩ := hf
  obtain ⟨hk,hl,d,hd,hd'⟩ := hg
  refine ⟨fun i ↦ (hf i).sub (hk i), fun s ↦ (hg' s).sub (hl s), c - d, ?_, ?_⟩
  · simp_rw [integral_sub (hf _) (hk _)]
    exact hc.sub hd
  · simp_rw [integral_sub (hg' _) (hl _)]
    exact hc'.sub hd'

private theorem Matches.sum {f : Fin n → V → W → ℝ}
    (h : ∀ j, Matches F G (f j)) :
    Matches F G (fun z A ↦ ∑ j, f j z A) := by
  have a := fun j ↦ (h j).1
  have b := fun j ↦ (h j).2.1
  choose c hc hc' using fun j ↦ (h j).2.2
  refine ⟨fun i ↦ integrable_finsetSum _ fun j _ ↦ a j i,
    fun s ↦ integrable_finsetSum _ fun j _ ↦ b j s, ∑ j, c j, ?_, ?_⟩
  · apply (tendsto_finsetSum Finset.univ (fun j _ ↦ hc j)).congr'
    exact Eventually.of_forall fun i ↦ (integral_finsetSum _ (fun j _ ↦ a j i)).symm
  · apply (tendsto_finsetSum Finset.univ (fun j _ ↦ hc' j)).congr'
    exact Eventually.of_forall fun s ↦ (integral_finsetSum _ (fun j _ ↦ b j s)).symm

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem matches_factor (e : Chart n X) (φ : 𝓓(domain e, ℝ))
    (hF : ∀ i, ∀ z ∈ e.val.target, ContinuousAt (F i) z)
    (hG : ∀ s, ∀ z ∈ e.val.target, ContinuousAt (G s) z)
    (h : ∀ ψ : 𝓓(domain e, ℝ), tsupport ψ ⊆ tsupport φ → ∀ a b : V,
      ∃ c : ℝ, Tendsto (fun i ↦ ∫ z, ψ z * F i z ![a,b] ∂coordHaar n) atTop (𝓝 c) ∧
        Tendsto (fun s ↦ ∫ z, ψ z * G s z ![a,b] ∂coordHaar n) (𝓝[>] 0) (𝓝 c))
    (r : V → ℝ) (hr : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ r z) (a b : V) :
    Matches F G (fun z A ↦ φ z * r z * A ![a,b]) := by
  have hs : tsupport (fun z ↦ φ z * r z) ⊆ tsupport φ := tsupport_mul_subset_left
  have hsm : ContDiff ℝ ∞ (fun z ↦ φ z * r z) := by
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    by_cases hz : z ∈ tsupport φ
    · exact φ.contDiff.contDiffAt.mul (hr z (φ.tsupport_subset hz))
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs z) hz))
  let ψ : 𝓓(domain e, ℝ) := ⟨_, hsm, φ.hasCompactSupport.mul_right, hs.trans φ.tsupport_subset⟩
  have hi (A : V → W) (hA : ∀ z ∈ e.val.target, ContinuousAt A z) :
      Integrable (fun z ↦ ψ z * A z ![a,b]) (coordHaar n) :=
    integrable_test_mul (coordHaar n) ψ _ fun z hz ↦
      (ContinuousAlternatingMap.apply ℝ V ℝ ![a,b]).continuous.continuousAt.comp (hA z hz)
  exact ⟨fun i ↦ hi _ (hF i), fun s ↦ hi _ (hG s), h ψ hs a b⟩



private theorem matches_trace (hp : IsKahler p) (e : Chart n X) (φ : 𝓓(domain e, ℝ))
    (hF : ∀ i, ∀ z ∈ e.val.target, ContinuousAt (F i) z)
    (hG : ∀ s, ∀ z ∈ e.val.target, ContinuousAt (G s) z)
    (h : ∀ ψ : 𝓓(domain e, ℝ), tsupport ψ ⊆ tsupport φ → ∀ a b : V,
      ∃ c : ℝ, Tendsto (fun i ↦ ∫ z, ψ z * F i z ![a,b] ∂coordHaar n) atTop (𝓝 c) ∧
        Tendsto (fun s ↦ ∫ z, ψ z * G s z ![a,b] ∂coordHaar n) (𝓝[>] 0) (𝓝 c)) :
    Matches F G (fun z A ↦ φ z * ((metricMatrix p e z)⁻¹ * fiberMatrix A).trace.re) := by
  let r := fun (z : V) (i j : Fin n) ↦ (metricMatrix p e z)⁻¹ i j
  let f := fun (i j : Fin n) (z : V) (A : W) ↦
    φ z * ((r z i j).re / 2) * A ![Pi.single j 1,I • Pi.single i 1] -
    φ z * ((r z i j).im / 2) * A ![Pi.single j 1,Pi.single i 1]
  have he : (fun z A ↦ φ z * ((metricMatrix p e z)⁻¹ * fiberMatrix A).trace.re) =
      fun z A ↦ ∑ i, ∑ j, f i j z A := by
    funext z A
    simp only [trace, diag_apply, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [fiberMatrix, Matrix.of_apply, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.add_im, Complex.mul_im, Complex.ofReal_im, I_im, I_re, f, r]
    ring
  rw [he]
  refine Matches.sum fun i ↦ Matches.sum fun j ↦ Matches.sub ?_ ?_
  · exact matches_factor e φ hF hG h (fun z ↦ (r z i j).re / 2)
      (fun z hz ↦ (Complex.reCLM.contDiff.contDiffAt.comp z
        (metricMatrix_inv_smooth hp e hz i j)).div_const 2) _ _
  · exact matches_factor e φ hF hG h (fun z ↦ (r z i j).im / 2)
      (fun z hz ↦ (Complex.imCLM.contDiff.contDiffAt.comp z
        (metricMatrix_inv_smooth hp e hz i j)).div_const 2) _ _

end Limits


private theorem exists_density (hp : IsKahler p) (e : Chart n X) (g : FunR)
    (hg : ∀ x, 0 ≤ g x) (hs : tsupport g ⊆ e.val.source) :
    ∃ φ : 𝓓(domain e, ℝ), (∀ z, 0 ≤ φ z) ∧ pushTest hp e φ = g := by
  let r (z : V) := CT.modelFactor n * (metricMatrix p e z).det.re
  let f := e.val.target.indicator (fun z ↦ g (e.val.symm z) * r z)
  have hc : IsCompact (e.val '' tsupport g) :=
    (HasCompactSupport.of_compactSpace g).image_of_continuousOn (e.val.continuousOn.mono hs)
  have hf : tsupport f ⊆ e.val '' tsupport g := by
    apply closure_minimal _ hc.isClosed
    intro z hz
    by_cases ht : z ∈ e.val.target
    · refine ⟨_, subset_tsupport _ ?_, e.val.right_inv ht⟩
      intro h
      exact hz (by simp only [f, indicator_of_mem ht, h, zero_mul])
    · exact (hz (indicator_of_notMem ht _)).elim
  have hd : tsupport f ⊆ e.val.target := hf.trans (image_subset_iff.mpr
    (fun _ hx ↦ e.val.map_source (hs hx)))
  have hsm : ContDiff ℝ ∞ f := by
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    by_cases hz : z ∈ e.val.target
    · have hr : ContDiffAt ℝ ∞ r z :=
        contDiffAt_const.mul (metricMatrix_det_smooth hp e hz)
      apply ((smooth_in_chart g e hz).mul hr).congr_of_eventuallyEq
      exact (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ indicator_of_mem hy _
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@hd z) hz))
  let φ : 𝓓(domain e, ℝ) := ⟨f,hsm,hc.of_isClosed_subset (isClosed_tsupport _) hf,hd⟩
  refine ⟨φ, ?_, ContMDiffMap.ext fun x ↦ ?_⟩
  · intro z
    change 0 ≤ f z
    by_cases hz : z ∈ e.val.target
    · rw [show f z = g (e.val.symm z) * r z from indicator_of_mem hz _]
      exact mul_nonneg (hg _) (mul_pos (CT.modelFactor_pos n) (metricMatrix_det_pos hp e hz)).le
    · exact (show f z = 0 from indicator_of_notMem hz _).ge
  · by_cases hx : x ∈ e.val.source
    · have hz := e.val.map_source hx
      rw [pushTest_apply hp e φ hx, Mass.normalize_apply]
      change f (e.val x) * (r (e.val x))⁻¹ = g x
      rw [show f (e.val x) = g (e.val.symm (e.val x)) * r (e.val x) from indicator_of_mem hz _,
        e.val.left_inv hx, mul_assoc, mul_inv_cancel₀
          (show r (e.val x) ≠ 0 from (mul_pos (CT.modelFactor_pos n)
            (metricMatrix_det_pos hp e hz)).ne'), mul_one]
    · rw [pushTest_zero hp e φ hx, image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)]

private theorem positive_of_charts (hp : IsKahler p) (L : FunR →ₗ[ℝ] ℝ)
    (h : ∀ a : X, ∀ φ : 𝓓(domain (achart V a), ℝ), (∀ z, 0 ≤ φ z) →
      0 ≤ L (pushTest hp (achart V a) φ)) (g : FunR) (hg : ∀ x, 0 ≤ g x) : 0 ≤ L g := by
  classical
  let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
  let U (a : X) := (achart V a).val.source
  have ho : ∀ a, IsOpen (U a) := fun a ↦ (achart V a).val.open_source
  have hU : univ ⊆ ⋃ a, U a := fun x _ ↦ mem_iUnion_of_mem x (mem_chart_source V x)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho hU
  have hcov : univ ⊆ ⋃ a : ↥s, U a := by
    intro x hx
    obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion_of_mem (⟨a,ha⟩ : ↥s) hx
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,V) isClosed_univ
    (fun a : ↥s ↦ U a) (fun a ↦ ho a) hcov
  let f (a : ↥s) : FunR := ⟨fun x ↦ ρ a x * g x, (ρ a).contMDiff.mul g.contMDiff⟩
  have he : g = ∑ a, f a := by
    refine ContMDiffMap.ext fun x ↦ ?_
    let ev : FunR →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ u x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    change g x = ev (∑ a, f a)
    rw [map_sum]
    change g x = ∑ a, ρ a x * g x
    rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one (mem_univ x), one_mul]
  rw [he,map_sum]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  have hs' : tsupport (f a) ⊆ U a := tsupport_mul_subset_left.trans (hρ a)
  obtain ⟨φ,hφ,hg'⟩ := exists_density hp (achart V a.val) (f a)
    (fun x ↦ mul_nonneg (ρ.nonneg a x) (hg x)) hs'
  rw [← hg']
  exact h _ _ hφ


private theorem local_trace_nonneg (hp : IsKahler p) (a : X) (t : ℝ)
    (φ : 𝓓(domain (achart V a), ℝ)) (hφ : ∀ z, 0 ≤ φ z)
    (F : ℕ → V → W) (Q : ℝ → ↥(closedForms n X))
    (hF : ∀ i, ∀ z ∈ (achart V a).val.target, ContinuousAt (F i) z)
    (hJ : ∀ i, ∀ z ∈ (achart V a).val.target, ∀ v w, F i z ![I • v,I • w] = F i z ![v,w])
    (hl : ∀ i, ∀ z ∈ (achart V a).val.target, ∀ v,
      t * p.val (achart V a) z ![v,I • v] ≤ F i z ![v,I • v])
    (h : ∀ ψ : 𝓓(domain (achart V a), ℝ), tsupport ψ ⊆ tsupport φ → ∀ v w : V,
      ∃ c : ℝ, Tendsto (fun i ↦ ∫ z, ψ z * F i z ![v,w] ∂coordHaar n) atTop (𝓝 c) ∧
        Tendsto (fun s ↦ ∫ z, ψ z * (Q s).val (achart V a) z ![v,w] ∂coordHaar n)
          (𝓝[>] 0) (𝓝 c))
    (d : ℝ) (hd : Tendsto (fun s ↦ smoothDensity hp (metricTrace hp (Q s - t • p))
      (pushTest hp (achart V a) φ)) (𝓝[>] 0) (𝓝 d)) : 0 ≤ d := by
  let e := achart V a
  let g := pushTest hp e φ
  let B := smoothDensity hp (metricTrace hp (t • p)) g
  have he (q : ↥(closedForms n X)) :
      smoothDensity hp (metricTrace hp q) g =
      ∫ z, φ z * metricTrace hp q (e.val.symm z) ∂coordHaar n := by
    rw [show smoothDensity hp (metricTrace hp q) g = smoothDensity hp g (metricTrace hp q) from
      integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)]
    exact DFunLike.congr_fun (pushTest_density hp a φ) (metricTrace hp q)
  have he' : B = ∫ z, φ z * ((n : ℝ) * t) ∂coordHaar n := by
    dsimp only [B]
    rw [he, map_smul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    change φ z * (t * metricTrace hp p (e.val.symm z)) = _
    rw [metricTrace_self, mul_comm t]
  obtain ⟨hi,_,c,hc,hc'⟩ := matches_trace (G := fun s ↦ (Q s).val e) hp e φ hF
    (fun s z hz ↦ ((Q s).property.2.1 e z hz).1.continuousAt) h
  have hbc : B ≤ c := by
    rw [he']
    have hb := integrable_test_mul (coordHaar n) φ (fun _ ↦ (n : ℝ) * t)
      (fun _ _ ↦ continuousAt_const)
    apply ge_of_tendsto hc
    refine Eventually.of_forall fun i ↦ integral_mono hb (hi i) ?_
    intro z
    dsimp only
    by_cases hz : z ∈ e.val.target
    · exact mul_le_mul_of_nonneg_left (lower_pair e hz _ (hJ i z hz) t (hl i z hz) hp) (hφ z)
    · rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport φ from fun hm ↦ hz (φ.tsupport_subset hm)),zero_mul,zero_mul]
  have hc'' : Tendsto (fun s ↦ smoothDensity hp (metricTrace hp (Q s - t • p)) g)
      (𝓝[>] 0) (𝓝 (c - B)) := by
    apply (hc'.sub_const B).congr'
    refine Eventually.of_forall fun s ↦ ?_
    dsimp only
    rw [map_sub, map_sub, LinearMap.sub_apply, he (Q s)]
    refine congrArg (fun r ↦ r - B) (integral_congr_ae (Eventually.of_forall fun z ↦ ?_))
    dsimp only
    by_cases hz : z ∈ e.val.target
    · exact congrArg (φ z * ·) (congrArg Complex.re (metricTrace_apply hp (Q s) e hz)).symm
    · rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport φ from fun hm ↦ hz (φ.tsupport_subset hm)),zero_mul,zero_mul]
  exact (sub_nonneg.mpr hbc).trans_eq (tendsto_nhds_unique hc'' hd)


variable [NeZero n] [ConnectedSpace X]

/-- The residual trace of a current bounded below by t times the background
is a finite positive measure. The same potential represents its Poisson
equation with background α − t p. -/
private theorem residual_trace {hp : IsKahler p} {t : ℝ} {ψ : X → WithBot ℝ}
    (hr : RepresentsCurrent hp α t ψ) :
    ∃ ν : @Measure X (borel X), IsFiniteMeasure ν ∧
      ν.real univ = (∫ x, metricTrace hp (α - t • p) x ∂μ(hp)) ∧
      ∀ g : FunR, (∫ x, metricTrace hp (ddC n X g) x * (ψ x).unbotD 0 ∂μ(hp)) =
        (∫ x, g x ∂ν) - ∫ x, g x * metricTrace hp (α - t • p) x ∂μ(hp) := by
  obtain ⟨ν,T,_,_,hi,hν,hm,he,_,_,hcoef,_,_,hreg⟩ := hr
  obtain ⟨v,_,_,hw⟩ := KAWA.Yau.smooth_approximation hp ν (metricTrace hp α) hm hi he
  let β := α - t • p
  let Q (s : ℝ) := α + ddC n X (v s)
  let L : FunR →ₗ[ℝ] ℝ :=
    smoothDensity hp (metricTrace hp β) + (Mass.ofFunction hp hi).comp (complexLaplacian hp)
  have hl (g : FunR) :
      Tendsto (fun s ↦ smoothDensity hp (metricTrace hp (Q s - t • p)) g)
        (𝓝[>] 0) (𝓝 (L g)) := by
    apply ((hw (metricTrace hp (ddC n X g))).const_add
      (smoothDensity hp (metricTrace hp β) g)).congr'
    refine Eventually.of_forall fun s ↦ ?_
    dsimp only
    rw [show Q s - t • p = β + ddC n X (v s) from add_sub_right_comm _ _ _,
      map_add,map_add,LinearMap.add_apply]
    refine congrArg (smoothDensity hp (metricTrace hp β) g + ·) ?_
    rw [smoothDensity_apply, integral_mul_trace_ddC_comm hp g (v s)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hpos : ∀ g : FunR, (∀ x, 0 ≤ g x) → 0 ≤ L g := by
    apply positive_of_charts hp
    intro a φ hφ
    obtain ⟨F,hF,hJ,_,ht,hlim⟩ := hreg a (tsupport φ) φ.hasCompactSupport φ.tsupport_subset
    refine local_trace_nonneg hp a t φ hφ F Q (fun i z hz ↦ (hF i z hz).continuousAt)
      hJ ht ?_ _ (hl _)
    intro ξ hξ u w
    refine ⟨_, hlim ξ hξ ![u,w], ?_⟩
    rw [hcoef]
    exact mixed_convergence hp α _ v hw a ξ u w
  obtain ⟨σ,hσ,hL⟩ := smooth_measure L hpos
  refine ⟨σ,hσ,?_,?_⟩
  · let one : FunR := ContMDiffMap.const 1
    have heq : (∫ x, one x ∂σ) = σ.real univ := by
      change (∫ _ : X, (1 : ℝ) ∂σ) = _
      rw [integral_const,smul_eq_mul,mul_one]
    rw [← heq, ← hL]
    change smoothDensity hp (metricTrace hp β) one +
      Mass.ofFunction hp hi (complexLaplacian hp (ContMDiffMap.const 1)) = _
    rw [complexLaplacian_const, map_zero, add_zero]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ one_mul _)
  · intro g
    rw [← hL]
    change _ = (smoothDensity hp (metricTrace hp β) g +
      Mass.ofFunction hp hi (complexLaplacian hp g)) - smoothDensity hp (metricTrace hp β) g
    rw [add_sub_cancel_left]
    rfl


/-- One family of global smooth potentials with the exact mean and the
trace lower bound n t. In all preferred charts, all mixed coefficients
converge to the current of the original potential. The lower bound on
the full (1,1)-form applies to the limit current only. -/
theorem strict_trace_approximation {hp : IsKahler p} {t : ℝ} {ψ : X → WithBot ℝ}
    (hr : RepresentsCurrent hp α t ψ) :
    ∃ (v : ℝ → FunR)
      (T : ∀ a : X, LocalRegularization.PositiveCurrent (domain (achart V a)) (imag n)),
      (∀ s > 0, classOf n X (α + ddC n X (v s)) = classOf n X α) ∧
      (∀ s > 0, ∀ x, (n : ℝ) * t ≤ metricTrace hp (α + ddC n X (v s)) x) ∧
      (∀ s > 0, (∫ x, v s x ∂μ(hp)) = ∫ x, (ψ x).unbotD 0 ∂μ(hp)) ∧
      (∀ g : FunR, Tendsto (fun s ↦ ∫ x, g x * v s x ∂μ(hp)) (𝓝[>] 0)
        (𝓝 (∫ x, g x * (ψ x).unbotD 0 ∂μ(hp)))) ∧
      (∀ x, (T x).IsClosed) ∧
      (∀ (x : X) (φ : 𝓓(domain (achart V x), ℝ)) (a b : V),
        (T x).act φ ![a,b] = (∫ z, φ z * α.val (achart V x) z ![a,b] ∂coordHaar n) +
          ∫ y, pushTest hp (achart V x) (leviTest φ a b) y * (ψ y).unbotD 0 ∂μ(hp)) ∧
      (∀ (x : X) (φ : 𝓓(domain (achart V x), ℝ)), (∀ z, 0 ≤ φ z) → ∀ a : V,
        t * (∫ z, φ z * p.val (achart V x) z ![a, Complex.I • a] ∂coordHaar n) ≤
          (T x).act φ ![a, Complex.I • a]) ∧
      ∀ (x : X) (φ : 𝓓(domain (achart V x), ℝ)) (a b : V),
        Tendsto (fun s ↦ ∫ z, φ z * (α + ddC n X (v s)).val (achart V x) z ![a,b] ∂coordHaar n)
          (𝓝[>] 0) (𝓝 ((T x).act φ ![a,b])) := by
  obtain ⟨ν,hν,hm,he⟩ := residual_trace hr
  obtain ⟨_,T,_,_,hi,_,_,_,_,hclosed,hcoef,hl,_⟩ := hr
  obtain ⟨v,hv,ht,hw⟩ := KAWA.Yau.smooth_approximation hp ν
    (metricTrace hp (α - t • p)) hm hi he
  refine ⟨v,T,fun s _ ↦ (class_eq_iff n X _ _).mpr ⟨v s,rfl⟩,?_,hv,hw,
    hclosed,hcoef,hl,?_⟩
  · intro s hs x
    have h := ht s hs x
    rw [map_sub,map_smul] at h
    change 0 ≤ metricTrace hp α x - t * metricTrace hp p x + metricTrace hp (ddC n X (v s)) x at h
    rw [metricTrace_self] at h
    rw [map_add]
    change (n : ℝ) * t ≤ metricTrace hp α x + metricTrace hp (ddC n X (v s)) x
    linarith
  · intro x φ a b
    rw [hcoef]
    exact mixed_convergence hp α _ v hw x φ a b

/-- The positive intersection ratio admits a global upper semicontinuous
integrable potential, conditional only on smooth elliptic regularity for
positive C² solutions of the logarithmic equation with smooth datum. -/
theorem ratio_potential_of_regular (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (hreg : ∀ (q : ↥(closedForms n X)) (_ : IsKahler q) (F : FunR) (u : X → ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) →
      (∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix q j z + chartLevi u j z).PosDef ∧
        Real.log ((metricMatrix q j z + chartLevi u j z).det.re /
          (metricMatrix q j z).det.re) = F (j.val.symm z)) →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ u) :
    let M := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let t := topPowerIntegral hp α / ((n : ℝ) * M)
    0 < M ∧ 0 < t ∧ HasGlobalPotential hp α t :=
  ratio_potential hp ha hv (prescribed_of_regular hp hreg)

end KAWA.Elliptic
