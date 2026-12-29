module

public import MClosed
import CTRegularSequence

/-!
# Local regularization preserving a variable metric lower bound

Subtract the smooth background before convolution and add it back at
each scale. This keeps the original pointwise lower bound everywhere
in the chart, even where the metric coefficients vary. Closedness and
convergence of all pairings are local to the chosen compact set.
-/

public section
namespace KAWA.Mass
open MeasureTheory Filter Set Matrix Complex
open scoped Topology Manifold ContDiff Distributions

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "W" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

private theorem integrable_coefficient (e : Chart n X) (φ : 𝓓(domain e, ℝ))
    (B : V → W) (hB : ∀ z ∈ e.val.target, ContinuousAt B z) (v : Fin 2 → V) :
    Integrable (fun z => φ z * B z v) (coordHaar n) := by
  have hg : ContinuousOn (fun z => B z v) e.val.target := fun z hz =>
    ((ContinuousAlternatingMap.apply ℝ V ℝ v).continuous.continuousAt.comp
      (hB z hz)).continuousWithinAt
  have hc : Continuous (fun z => φ z * B z v) :=
    (φ.contDiff.continuous.continuousOn.mul hg).continuous_of_tsupport_subset e.val.open_target
      (tsupport_mul_subset_left.trans φ.tsupport_subset)
  exact hc.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right

private theorem shifted_integral (e : Chart n X) (φ : 𝓓(domain e, ℝ)) (v : Fin 2 → V)
    (t : ℝ) (B : V → W) (hB : ContDiff ℝ ∞ B) (p : ↥(closedForms n X)) :
    (∫ z, φ z * (B + t • p.val e) z v ∂coordHaar n) =
      (∫ z, φ z * B z v ∂coordHaar n) + t * (∫ z, φ z * p.val e z v ∂coordHaar n) := by
  have h₁ := integrable_coefficient e φ B (fun z _ => hB.continuous.continuousAt) v
  have h₂ := integrable_coefficient e φ (p.val e)
    (fun z hz => (p.property.2.1 e z hz).1.continuousAt) v
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_add, mul_left_comm (φ _) t]
  rw [integral_add h₁ (h₂.const_mul t), integral_const_mul]

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}

private theorem shifted_action (hp : IsKahler p) (α : ↥(closedForms n X))
    (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (t : ℝ) (L : Test n X) :
    action hp (α - t • p) u L = action hp α u L - t * pair hp L p := by
  rw [action_apply, action_apply, map_sub, map_smul, smul_eq_mul, sub_add_eq_add_sub]

/-- One local sequence realizes the given lower bound at every scale and
converges to the original current on all tests supported in the compact set. -/
theorem exists_chart_regularization (hp : IsKahler p) (α : ↥(closedForms n X))
    (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ action hp α u L)
    (t : ℝ) (ht : ∀ L ∈ tests n X, t * pair hp L p ≤ action hp α u L)
    (a : X) {K : Set V} (hK : IsCompact K) (hΩ : K ⊆ (achart V a).val.target) :
    ∃ F : ℕ → V → W,
      (∀ i, ∀ z ∈ (achart V a).val.target, ContDiffAt ℝ ∞ (F i) z) ∧
      (∀ i, ∀ z ∈ (achart V a).val.target, ∀ v w,
        F i z ![I • v, I • w] = F i z ![v, w]) ∧
      (∀ i, ∀ z ∈ K, extDeriv (F i) z = 0) ∧
      (∀ i, ∀ z ∈ (achart V a).val.target, ∀ v,
        t * p.val (achart V a) z ![v, I • v] ≤ F i z ![v, I • v]) ∧
      ∀ φ : 𝓓(domain (achart V a), ℝ), tsupport φ ⊆ K → ∀ v : Fin 2 → V,
        Tendsto (fun i => ∫ z, φ z * F i z v ∂coordHaar n) atTop
          (𝓝 ((chartCurrent hp (achart V a) (action hp α u) hT).act φ v)) := by
  let e := achart V a
  have hS : ∀ L ∈ tests n X, 0 ≤ action hp (α - t • p) u L := by
    intro L hL
    rw [shifted_action, sub_nonneg]
    exact ht L hL
  obtain ⟨G, hd, hinv, hpos, hcl, _, hlim⟩ :=
    (chartCurrent hp e (action hp (α - t • p) u) hS).exists_regularization (coordHaar n)
      (chartCurrent_closed hp _ u hS a) hK hΩ
  have hb (z : V) (hz : z ∈ e.val.target) : ContDiffAt ℝ ∞ (t • p.val e) z :=
    (p.property.2.1 e z hz).1.const_smul t
  refine ⟨fun i => G i + t • p.val e, fun i z hz => (hd i).contDiffAt.add (hb z hz),
    ?_, ?_, ?_, ?_⟩
  · intro i z hz v w
    have hJ : p.val e z ![I • v, I • w] = p.val e z ![v, w] := by
      rw [metricMatrix_eval p e hz, metricMatrix_eval p e hz, star_smul, mulVec_smul,
        smul_dotProduct, dotProduct_smul, Complex.star_def, conj_I, smul_smul,
        neg_mul, I_mul_I, neg_neg, one_smul]
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, hJ]
    exact congrArg (· + t • p.val e z ![v, w]) (hinv i z v w)
  · intro i z hz
    rw [extDeriv_add ((hd i).differentiable (by simp) z)
      ((hb z (hΩ hz)).differentiableAt (by simp)), hcl i z hz, extDeriv_smul,
      (p.property.2.1 e z (hΩ hz)).2.1, smul_zero, add_zero]
  · intro i z _ v
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    exact le_add_of_nonneg_left (hpos i z v)
  · intro φ hφ v
    have hlim' := hlim φ hφ v
    rw [chartCurrent_apply, shifted_action, pair_probePair hp a,
      ← LocalRegularization.tuple_eq v] at hlim'
    rw [chartCurrent_apply]
    simp_rw [shifted_integral e φ v t _ (hd _) p]
    simpa only [e, sub_add_cancel] using hlim'.add_const
      (t * (∫ z, φ z * p.val e z v ∂coordHaar n))

end KAWA.Mass
