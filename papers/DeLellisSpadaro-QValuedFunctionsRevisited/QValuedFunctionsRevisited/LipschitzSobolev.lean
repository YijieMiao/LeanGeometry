module

public import QValuedFunctionsRevisited.IntrinsicEnergy
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Lipschitz maps in the intrinsic Sobolev class

For a global Lipschitz map, every scalar distance probe satisfies the required weak
partial derivative identity. The same Lipschitz constant bounds every direction,
uniformly over probes.
-/

public section
namespace BoundaryMinimizers
open MeasureTheory Set
open scoped ContDiff ENNReal NNReal

private theorem weakPartial_lineDeriv {m : ℕ} (Ω : Set (Source m)) {K : ℝ≥0}
    {f : Source m → ℝ} (hf : LipschitzWith K f) (j : Fin m) :
    IsWeakPartial Ω f (fun x => lineDeriv ℝ f x (EuclideanSpace.single j 1)) j := by
  intro φ hφ hs hsub
  obtain ⟨K', hlip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hφ (by simp)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport (fun hm => hx (hsub hm))])]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun hm => hx (hsub hm))])]
  rw [LipschitzWith.integral_lineDeriv_mul_eq hf hlip hs]
  simp_rw [(hφ.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv, map_neg,
    neg_mul, integral_neg, mul_comm _ (f _)]

/-- A globally Lipschitz unordered map belongs locally to every intrinsic W¹ᵖ class,
including p = ∞, with its Lipschitz constant as a common bound. -/
theorem memMetricSobolev_of_lipschitz {m Q : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (Source m)) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {K : ℝ≥0} {u : Source m → Sym E Q}
    (hu : ∀ x y, matchingDist (u x) (u y) ≤ K * dist x y) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    MemMetricSobolev Ω p u ∧ IsSobolevBound Ω p u (fun _ _ => K) := by
  let _ := matchingMetric Q E
  let : MeasurableSpace (Sym E Q) := borel _
  let : BorelSpace (Sym E Q) := ⟨rfl⟩
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hu' : LipschitzWith K u := LipschitzWith.of_dist_le_mul hu
  suffices H : IsSobolevBound Ω p u (fun _ _ => K) from
    ⟨⟨hp, hu'.continuous.measurable.aemeasurable, _, H⟩, H⟩
  refine ⟨fun _ => ⟨memLp_const _, .of_forall fun _ => K.coe_nonneg⟩, fun T => ?_⟩
  let f := fun x => matchingDist (u x) T
  have hf : LipschitzWith K f := LipschitzWith.of_dist_le_mul fun x y =>
    (dist_dist_dist_le_left (u x) (u y) T).trans (hu x y)
  obtain ⟨C,hC⟩ := hb.isCompact_closure.bddAbove_image hf.continuous.norm.continuousOn
  refine ⟨MemLp.of_bound hf.continuous.aestronglyMeasurable C ?_, fun j => ?_⟩
  · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact hC (Set.mem_image_of_mem _ (subset_closure hx))
  · let v : Source m := EuclideanSpace.single j 1
    refine ⟨fun x => lineDeriv ℝ f x v, (hf.memLp_lineDeriv v).mono_exponent le_top,
      weakPartial_lineDeriv Ω hf j, .of_forall fun x => ?_⟩
    simpa [v, Real.norm_eq_abs] using (norm_lineDeriv_le_of_lipschitz ℝ hf (x₀ := x) (v := v))

end BoundaryMinimizers
