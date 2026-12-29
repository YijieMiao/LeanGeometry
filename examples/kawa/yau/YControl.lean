module

public import YEquivalence
public import YExp

/-! # Exponential transformation of a path solution -/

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
/-- A lower bound on the heat average of this function will control
oscillation without any a priori estimate on the minimum. -/
theorem exponential_control [NeZero n] [Nonempty X] (hp : IsKahler p) (F : FunR) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 0 < k → ∀ (u : FunR) (q : ↥(closedForms n X)),
        IsKahler q → q = p + ddC n X u →
        (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
        ∃ (w : FunR) (m : ℝ), (∀ x, m ≤ u x) ∧
          (∀ x, w x = Real.exp (-A * (u x - m))) ∧
          (∀ x, 0 ≤ w x) ∧ (∃ x, w x = 1) ∧
          ∀ x, -D ≤ metricTrace hp (ddC n X w) x := by
  obtain ⟨A,B,hA,hB,ht⟩ := path_trace hp F
  refine ⟨A,A * B,hA,mul_pos hA hB,?_⟩
  intro s hs k hk u q hq hu he
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty u.contMDiff.continuous.continuousOn
  obtain ⟨w,hw,hd⟩ := exp_lower hp u A (u y) hA
  have hm (x : X) : u y ≤ u x := hy (mem_univ x)
  refine ⟨w,u y,hm,hw,fun x ↦ by rw [hw]; exact (Real.exp_pos _).le,
    ⟨y,by rw [hw, sub_self, mul_zero, Real.exp_zero]⟩,?_⟩
  intro x
  have h := ht s hs k hk u q hq hu he (u y) hm x
  have ht' : metricTrace hp (ddC n X u) x ≤ B * Real.exp (A * (u x - u y)) := by
    rw [hu, map_add] at h
    change metricTrace hp p x + metricTrace hp (ddC n X u) x ≤ _ at h
    exact (le_add_of_nonneg_left (metricTrace_nonneg hp hp x)).trans h
  refine (le_trans ?_ (hd x))
  rw [neg_mul, neg_le_neg_iff, hw, neg_mul, Real.exp_neg]
  let E := Real.exp (A * (u x - u y))
  have hE : 0 < E := Real.exp_pos _
  calc
    _ ≤ A * E⁻¹ * (B * E) :=
      mul_le_mul_of_nonneg_left ht' (mul_nonneg hA.le (inv_nonneg.mpr hE.le))
    _ = A * B := by field_simp

end KAWA.Yau
