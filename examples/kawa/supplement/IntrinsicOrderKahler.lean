module

public import IntrinsicOrderEstimate
public import LeanGeometry.Geometry.Kahler.MetricDensity

/-!
# Real tensor estimates in complex Kähler charts

The coefficients are those of the repository's `metricMatrix`, with
antiholomorphic row index. Its real and imaginary pairings recover,
respectively, the Riemannian metric and the real alternating two-form.
All directional derivatives and norms below use real scalars.
-/

public section
noncomputable section
namespace KAWA.RealChart
open Set Function Matrix Complex
open scoped ContDiff Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Bilin" => (V →L[ℝ] V →L[ℝ] ℝ)

private def pairRight (L : ℂ →L[ℝ] ℝ) (A : Mat) (u : V) : V →ₗ[ℝ] ℝ where
  toFun v := 2 * L (star u ⬝ᵥ (A *ᵥ v))
  map_add' x y := by rw [mulVec_add,dotProduct_add,map_add,mul_add]
  map_smul' c x := by
    rw [mulVec_smul,dotProduct_smul,map_smul,RingHom.id_apply,smul_eq_mul,smul_eq_mul]
    ring

private def pairBoth (L : ℂ →L[ℝ] ℝ) (A : Mat) : V →ₗ[ℝ] V →L[ℝ] ℝ where
  toFun u := (pairRight L A u).toContinuousLinearMap
  map_add' x y := by
    ext v
    change 2 * L (star (x+y) ⬝ᵥ (A *ᵥ v)) =
      2 * L (star x ⬝ᵥ (A *ᵥ v)) + 2 * L (star y ⬝ᵥ (A *ᵥ v))
    rw [star_add,add_dotProduct,map_add,mul_add]
  map_smul' c x := by
    ext v
    change 2 * L (star (c • x) ⬝ᵥ (A *ᵥ v)) = c * (2 * L (star x ⬝ᵥ (A *ᵥ v)))
    rw [star_smul,star_trivial,smul_dotProduct,map_smul,smul_eq_mul]
    ring

/-- Real bilinear pairing in the matrix coordinates of `metricMatrix`. -/
def matrixPair (L : ℂ →L[ℝ] ℝ) : Mat →L[ℝ] Bilin :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ (pairBoth L A).toContinuousLinearMap
      map_add' := by
        intro A B
        ext u v
        change 2 * L (star u ⬝ᵥ ((A+B) *ᵥ v)) =
          2 * L (star u ⬝ᵥ (A *ᵥ v)) + 2 * L (star u ⬝ᵥ (B *ᵥ v))
        rw [add_mulVec,dotProduct_add,map_add,mul_add]
      map_smul' := by
        intro c A
        ext u v
        change 2 * L (star u ⬝ᵥ ((c • A) *ᵥ v)) = c * (2 * L (star u ⬝ᵥ (A *ᵥ v)))
        rw [smul_mulVec,dotProduct_smul,map_smul,smul_eq_mul]
        ring }

theorem matrixPair_apply (L : ℂ →L[ℝ] ℝ) (A : Mat) (u v : V) :
    matrixPair L A u v = 2 * L (star u ⬝ᵥ (A *ᵥ v)) := by rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

/-- Real background metric in the original complex coordinates. -/
@[expose] def chartMetric (g : ↥(closedForms n X)) (e : Chart n X) : V → Bilin :=
  matrixPair reCLM ∘ metricMatrix g e

/-- Real two-form with all tensor indices kept. -/
@[expose] def chartForm (w : ↥(closedForms n X)) (e : Chart n X) : V → V [×2]→L[ℝ] ℝ :=
  bilinearTensor V ∘ (matrixPair imCLM ∘ metricMatrix w e)

theorem chartMetric_apply (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (u v : V) :
    chartMetric w e z u v = w.val e z ![u, I • v] := by
  rw [metricMatrix_eval w e hz,mulVec_smul,dotProduct_smul,smul_eq_mul,I_mul_im]
  rfl

theorem chartForm_apply (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (v : Fin 2 → V) :
    chartForm w e z v = w.val e z v := by
  have he : ![v 0,v 1] = v := by ext i; fin_cases i <;> rfl
  exact (metricMatrix_eval w e hz (v 0) (v 1)).symm.trans (congrArg (w.val e z) he)

theorem chartMetric_symm (g : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (u v : V) :
    chartMetric g e z u v = chartMetric g e z v u := by
  change 2 * (star u ⬝ᵥ (metricMatrix g e z *ᵥ v)).re =
    2 * (star v ⬝ᵥ (metricMatrix g e z *ᵥ u)).re
  rw [← star_hermitian_pairing (metricMatrix_isHermitian g e hz),Complex.star_def,conj_re]

/-- The background metric is smooth on the chart target, without any
assumption on the extension of a form outside that target. -/
theorem contDiffOn_chartMetric (g : ↥(closedForms n X)) (e : Chart n X) :
    ContDiffOn ℝ ∞ (chartMetric g e) e.val.target :=
  (matrixPair reCLM).contDiff.comp_contDiffOn (fun _ hz ↦
    (metricMatrix_smooth g e hz).contDiffWithinAt)

set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 1024 in
private theorem change_bounds {U K : Set V} (ho : IsOpen U) (hk : IsCompact K)
    (hs : K ⊆ U) (g : ↥(closedForms n X)) (e : Chart n X) (he : U ⊆ e.val.target)
    (hp : ∀ z ∈ U, ∀ v : V, v ≠ 0 → 0 < g.val e z ![v, I • v]) (k : ℕ)
    (L : ℂ →L[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ↥(closedForms n X), ∀ z ∈ K, ∀ B : ℝ, 0 ≤ B →
      (∀ i ≤ k, ‖iteratedFDeriv ℝ i (metricMatrix w e) z‖ ≤ B) →
      (∑ j ∈ Finset.range (k+1), metricNorm (chartMetric g e z)
        (covariantJet (christoffel (chartMetric g e))
          (bilinearTensor V ∘ (matrixPair L ∘ metricMatrix w e)) j z)) ≤ C * B := by
  have hpos : ∀ z ∈ U, ∀ v ≠ 0, 0 < chartMetric g e z v v := by
    intro z hz v hv
    rw [chartMetric_apply g e (he hz)]
    exact hp z hz v hv
  obtain ⟨C,hC,hc⟩ := exists_real_bilinear_covariantJet_bound ho hk hs
    ((contDiffOn_chartMetric g e).mono he) (fun _ hz ↦ chartMetric_symm g e (he hz)) hpos k
  let Q : (Fin n → Fin n → ℂ) →L[ℝ] Bilin := matrixPair (n := n) L
  refine ⟨C * ‖Q‖,mul_nonneg hC (norm_nonneg _),?_⟩
  intro w z hz B hB hb
  have hd : ContDiffOn ℝ ∞ (fun z ↦ (metricMatrix w e z : Fin n → Fin n → ℂ)) U :=
    fun _ hx ↦ (metricMatrix_smooth w e (he hx)).contDiffWithinAt
  rw [mul_assoc]
  refine hc _ (Q.contDiff.comp_contDiffOn hd) z hz _ (mul_nonneg (norm_nonneg _) hB) ?_
  intro i hi
  exact (Q.norm_iteratedFDeriv_comp_left (hd.contDiffAt (ho.mem_nhds (hs hz)))
    (n := i) (by simp)).trans (mul_le_mul_of_nonneg_left (hb i hi) (norm_nonneg _))

/-- Real intrinsic estimates of all orders through k for both the
two-form and its associated metric, from coordinate estimates on the
Hermitian matrix. Only the background is assumed positive, and only
on the open set. The same constant works for every time slice. -/
theorem exists_kahler_chart_bound {U K : Set V} (ho : IsOpen U) (hk : IsCompact K)
    (hs : K ⊆ U) (g : ↥(closedForms n X)) (e : Chart n X) (he : U ⊆ e.val.target)
    (hp : ∀ z ∈ U, ∀ v : V, v ≠ 0 → 0 < g.val e z ![v, I • v]) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ↥(closedForms n X), ∀ z ∈ K, ∀ B : ℝ, 0 ≤ B →
      (∀ i ≤ k, ‖iteratedFDeriv ℝ i (metricMatrix w e) z‖ ≤ B) →
      (∑ j ∈ Finset.range (k+1), metricNorm (chartMetric g e z)
        (covariantJet (christoffel (chartMetric g e)) (chartForm w e) j z)) +
      (∑ j ∈ Finset.range (k+1), metricNorm (chartMetric g e z)
        (covariantJet (christoffel (chartMetric g e))
          (bilinearTensor V ∘ chartMetric w e) j z)) ≤ C * B := by
  obtain ⟨C,hC,hc⟩ := change_bounds ho hk hs g e he hp k imCLM
  obtain ⟨D,hD,hd⟩ := change_bounds ho hk hs g e he hp k reCLM
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro w z hz B hB hb
  rw [add_mul]
  exact add_le_add (hc w z hz B hB hb) (hd w z hz B hB hb)

end KAWA.RealChart
