module

public import CTRegularCurrent
public import CTRegularWeak

/-!
# Convolution of local positive currents

The output is a smooth field of actual alternating forms. In a region where the
cutoff is identically one on the translated support, the exterior derivative
vanishes for every distributionally closed input.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric TopologicalSpace MeasureTheory
open scoped ContDiff BoundedContinuousFunction Distributions

namespace KAWA.LocalRegularization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}

theorem cut_eq_of_eq_one (χ : 𝓓(Ω, ℝ)) (ψ : 𝓓((⊤ : Opens E), ℝ))
    (h : ∀ y ∈ tsupport ψ, χ y = 1) : ⇑(cut χ ψ) = ⇑ψ := by
  funext y
  rw [cut_apply]
  by_cases hy : y ∈ tsupport ψ
  · rw [h y hy, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

theorem cut_lineDeriv (χ : 𝓓(Ω, ℝ)) (ψ : 𝓓((⊤ : Opens E), ℝ))
    (h : ∀ y ∈ tsupport ψ, χ y = 1) (v : E) :
    cut χ (TestFunction.lineDerivCLM ℝ v ψ) = TestFunction.lineDerivCLM ℝ v (cut χ ψ) := by
  ext y
  rw [cut_apply, TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le _ le_top,
    TestFunction.fderivCLM_apply_of_le _ le_top, cut_eq_of_eq_one χ ψ h]
  by_cases hy : y ∈ tsupport ψ
  · rw [h y hy, one_mul]
  · rw [fderiv_of_notMem_tsupport ℝ hy, zero_apply, mul_zero]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The normalized translated bump as a compactly supported smooth test. -/
def bumpTest (b : ContDiffBump (0 : E)) (x : E) : 𝓓((⊤ : Opens E), ℝ) :=
  ⟨fun y ↦ b.normed μ (x - y), b.contDiff_normed.comp (contDiff_const.sub contDiff_id),
    b.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x), fun _ _ ↦ trivial⟩

theorem tsupport_bumpTest (b : ContDiffBump (0 : E)) (x : E) :
    tsupport (bumpTest μ b x) = closedBall x b.rOut := by
  change tsupport (b.normed μ ∘ Homeomorph.subLeft x) = _
  rw [tsupport_comp_eq_preimage, b.tsupport_normed_eq]
  ext y
  change dist (x - y) 0 ≤ b.rOut ↔ dist y x ≤ b.rOut
  rw [dist_zero_right, ← dist_eq_norm, dist_comm]

theorem fderiv_bumpKernel_eq (b : ContDiffBump (0 : E)) (x v : E) :
    fderiv ℝ (bumpKernel μ b) x v =
      -TestFunction.toBoundedContinuousFunctionCLM ℝ
        (TestFunction.lineDerivCLM ℝ v (bumpTest μ b x) : 𝓓((⊤ : Opens E), ℝ)) := by
  ext y
  rw [fderiv_bumpKernel_apply]
  change _ = -((TestFunction.lineDerivCLM ℝ v (bumpTest μ b x) :
    𝓓((⊤ : Opens E), ℝ)) y)
  rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le _ le_top]
  have hd := ((b.contDiff_normed (μ := μ) (n := ⊤)).differentiable (by simp)
    (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
  change _ = -(fderiv ℝ (b.normed μ ∘ (fun z ↦ x - z)) y v)
  rw [hd.fderiv]
  simp

namespace PositiveCurrent

variable {J : E →ₗ[ℝ] E} (T : PositiveCurrent Ω J)
local notation "W" => (E [⋀^Fin 2]→L[ℝ] ℝ)

/-- Smooth the cutoff current on the entire model space. -/
def regularize (χ : 𝓓(Ω, ℝ)) (b : ContDiffBump (0 : E)) (x : E) : W :=
  T.act (cut χ (bumpTest μ b x))

theorem regularize_invariant (χ : 𝓓(Ω, ℝ)) (b : ContDiffBump (0 : E)) (x v w : E) :
    T.regularize μ χ b x ![J v, J w] = T.regularize μ χ b x ![v, w] :=
  T.invariant _ _ _

theorem regularize_nonneg (χ : 𝓓(Ω, ℝ)) (hχ : ∀ y, 0 ≤ χ y)
    (b : ContDiffBump (0 : E)) (x v : E) :
    0 ≤ T.regularize μ χ b x ![v, J v] :=
  T.positive _ (fun y ↦ mul_nonneg (hχ y) (b.nonneg_normed _)) _

theorem contDiff_regularize (χ : 𝓓(Ω, ℝ)) (hχ : ∀ y, 0 ≤ χ y) (b : ContDiffBump (0 : E)) :
    ContDiff ℝ ∞ (T.regularize μ χ b) := by
  apply contDiff_form
  intro v w
  obtain ⟨L, hL⟩ := T.exists_coefficient_extension χ hχ ![v, w]
  have heq : (fun x ↦ T.regularize μ χ b x ![v, w]) = L ∘ bumpKernel μ b :=
    funext fun x ↦ (hL (bumpTest μ b x)).symm
  rw [heq]
  exact L.contDiff.comp (contDiff_bumpKernel μ b)

theorem fderiv_regularize_apply (χ : 𝓓(Ω, ℝ)) (hχ : ∀ y, 0 ≤ χ y)
    (b : ContDiffBump (0 : E)) (x : E) (h : ∀ y ∈ closedBall x b.rOut, χ y = 1)
    (v : E) (z : Fin 2 → E) :
    fderiv ℝ (fun t ↦ T.regularize μ χ b t z) x v =
      -T.act (TestFunction.lineDerivCLM ℝ v (cut χ (bumpTest μ b x))) z := by
  obtain ⟨L, hL⟩ := T.exists_coefficient_extension χ hχ z
  have heq : (fun t ↦ T.regularize μ χ b t z) = L ∘ bumpKernel μ b :=
    funext fun t ↦ (hL (bumpTest μ b t)).symm
  have hd := L.hasFDerivAt.comp x
    (((contDiff_bumpKernel μ b).differentiable (by simp)) x).hasFDerivAt
  rw [heq, hd.fderiv, ContinuousLinearMap.comp_apply, fderiv_bumpKernel_eq, map_neg,
    hL, cut_lineDeriv χ (bumpTest μ b x) (by rwa [tsupport_bumpTest])]

theorem extDeriv_regularize (hT : T.IsClosed) (χ : 𝓓(Ω, ℝ)) (hχ : ∀ y, 0 ≤ χ y)
    (b : ContDiffBump (0 : E)) (x : E) (h : ∀ y ∈ closedBall x b.rOut, χ y = 1) :
    extDeriv (T.regularize μ χ b) x = 0 := by
  ext z
  rw [extDeriv_apply ((T.contDiff_regularize μ χ hχ b).differentiable (by simp) x)]
  simp_rw [T.fderiv_regularize_apply μ χ hχ b x h, smul_neg, Finset.sum_neg_distrib,
    hT (cut χ (bumpTest μ b x)) z, neg_zero]
  rfl

theorem tendsto_regularize {ι : Type*} {l : Filter ι} {b : ι → ContDiffBump (0 : E)}
    (χ : 𝓓(Ω, ℝ)) (hχ : ∀ y, 0 ≤ χ y) (hb : Tendsto (fun i ↦ (b i).rOut) l (𝓝 0))
    (φ : 𝓓(Ω, ℝ)) (hφ : ∀ y ∈ tsupport φ, χ y = 1) (z : Fin 2 → E) :
    Tendsto (fun i ↦ ∫ x, φ x * T.regularize μ χ (b i) x z ∂μ) l (𝓝 (T.act φ z)) := by
  obtain ⟨L, hL⟩ := T.exists_coefficient_extension χ hχ z
  let ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, fun _ _ ↦ trivial⟩
  have hψ : cut χ ψ = φ := TestFunction.ext fun y ↦ congrFun (cut_eq_of_eq_one χ ψ hφ) y
  have heq (i : ι) (x : E) : T.regularize μ χ (b i) x z = L (bumpKernel μ (b i) x) :=
    (hL (bumpTest μ (b i) x)).symm
  have ht := tendsto_dual_convolution μ L ψ hb
  rw [hL, hψ] at ht
  simp_rw [heq]
  exact ht

end PositiveCurrent
end KAWA.LocalRegularization
