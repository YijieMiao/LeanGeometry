module

public import ScalarNormDef
import LeanGeometry.KahlerRicciFlow.ShiftJets
import LeanGeometry.Geometry.Kahler.GlobalPotential

/-!
# All scalar Cᵏ estimates from local real jets

Tosatti, KAWA Theorem 3.6, (3.12), p. 17. The constants for passing
to the background connection depend only on the background and the
chosen compact subcharts. The same finite cover works for every field.
-/

public section
noncomputable section
namespace KAWA
open Set RealChart
open scoped Manifold ContDiff

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

private theorem metric_norm_nonneg {m : ℕ} (a : V →L[ℝ] V →L[ℝ] ℝ) (T : V [×m]→L[ℝ] ℝ) :
    0 ≤ metricNorm a T := by
  unfold metricNorm
  split
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- A single conversion constant works for all mixed components through k. -/
theorem scalarMixedAt_bound (hb : IsKahler b) (k : ℕ) (e : Chart n X)
    {K : Set V} (hk : IsCompact K) (hs : K ⊆ e.val.target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : FunR, ∀ z ∈ K, ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ k, ‖iteratedFDeriv ℝ j (f ∘ e.val.symm) z‖ ≤ B) →
      ∀ p q : ℕ, p+q ≤ k → scalarMixedAt b f p q e z ≤ C * B := by
  have hp (z : V) (hz : z ∈ e.val.target) (v : V) (hv : v ≠ 0) :
      0 < chartMetric b e z v v := by
    rw [chartMetric_apply b e hz]
    exact hb e z hz v hv
  obtain ⟨C,hC,h⟩ := exists_metricNorm_covariantJet_bound e.val.open_target hk hs
    (contDiffOn_chartMetric b e) (fun _ hz ↦ chartMetric_symm b e hz) hp 0 k
  refine ⟨C,hC,?_⟩
  intro f z hz B hB hD p q hle
  have hz' := hs hz
  have hT (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i (scalarTensor f e) z‖ ≤ B := by
    let L := (continuousMultilinearCurryFin0 ℝ V ℝ).symm.toLinearIsometry
    change ‖iteratedFDeriv ℝ i (L ∘ (f ∘ e.val.symm)) z‖ ≤ B
    rw [L.norm_iteratedFDeriv_comp_left (smooth_in_chart f e hz') (by simp)]
    exact hD i hi
  have hsum := h _ (scalarTensor_smooth f e) z hz B hB hT
  unfold scalarMixedAt
  refine (mixedNorm_le (chartMetric_symm b e hz') (hp z hz') (chartMetric_chartJ b e hz')
    chartJ_sq _ _).trans (le_trans ?_ hsum)
  exact Finset.single_le_sum (f := fun j ↦ metricNorm (chartMetric b e z)
    (covariantJet (christoffel (chartMetric b e)) (scalarTensor f e) j z))
    (fun _ _ ↦ metric_norm_nonneg _ _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
/-- Assemble separate suprema with a common pointwise bound. This
also covers an empty manifold via the real supremum convention. -/
theorem scalarCKNorm_le {f : FunR} {k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ∀ p q : ℕ, p+q ≤ k → scalarMixedSize b f p q x ≤ C) :
    scalarCKNorm b f k ≤ (OpenDomain.mixedOrders k).card * C := by
  unfold scalarCKNorm
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rcases (range (scalarMixedSize b f i.1 i.2)).eq_empty_or_nonempty with he|hn
  · rwa [he,Real.sSup_empty]
  refine csSup_le hn ?_
  rintro _ ⟨x,rfl⟩
  exact h x _ _ (OpenDomain.mem_mixedOrders.mp hi).2

/-- Fix a finite cover before both the pointwise and the limiting
arguments. In particular no dependence on a flow parameter is needed. -/
theorem scalarCKNorm_control (hb : IsKahler b) (k : ℕ) :
    ∃ (s : Finset X) (e : X → Chart n X) (L : X → Set V) (A : ℝ),
      (∀ i, IsCompact (L i) ∧ L i ⊆ (e i).val.target) ∧ 0 ≤ A ∧
      ∀ f : FunR, ∀ B : ℝ, 0 ≤ B →
        (∀ i ∈ s, ∀ j ≤ k, ∀ z ∈ L i, ‖iteratedFDeriv ℝ j (f ∘ (e i).val.symm) z‖ ≤ B) →
        scalarCKNorm b f k ≤ A * B := by
  classical
  obtain ⟨s,e,L,hL,hcover⟩ := exists_compact_chart_cover n X
  choose C hC h using fun i ↦ scalarMixedAt_bound hb k (e i) (hL i).1 (hL i).2
  have hn : 0 ≤ ∑ i ∈ s, C i := Finset.sum_nonneg fun i _ ↦ hC i
  refine ⟨s,e,L,(OpenDomain.mixedOrders k).card * ∑ i ∈ s, C i,hL,
    mul_nonneg (Nat.cast_nonneg _) hn,?_⟩
  intro f B hB hD
  rw [mul_assoc]
  apply scalarCKNorm_le (mul_nonneg hn hB)
  intro x p q hle
  obtain ⟨i,hi,he,hx⟩ := hcover x
  rw [scalarMixedSize_eq hb f p q (e i) he]
  have hw := interior_subset hx
  exact (h i f _ hw B hB (fun j hj ↦ hD i hi j hj _ hw) p q hle).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ ↦ hC i) hi) hB)

/-- Uniform bounds on compact subcharts give the full scalar estimate
of order k, with one constant for every function in the family. -/
theorem scalarCKNorm_bound (hb : IsKahler b) (k : ℕ) (P : FunR → Prop)
    (hP : ∀ (e : Chart n X) {K : Set V}, IsCompact K → K ⊆ e.val.target →
      ∀ j : ℕ, ∃ C : ℝ, ∀ f : FunR, P f → ∀ z ∈ K,
        ‖iteratedFDeriv ℝ j (f ∘ e.val.symm) z‖ ≤ C) :
    ∃ C : ℝ, ∀ f : FunR, P f → scalarCKNorm b f k ≤ C := by
  classical
  obtain ⟨s,e,L,A,hL,_,h⟩ := scalarCKNorm_control hb k
  choose C hC using fun i j ↦ hP (e i) (hL i).1 (hL i).2 j
  let B := ∑ i ∈ s, ∑ j ∈ Finset.range (k+1), |C i j|
  have hn (i) : 0 ≤ ∑ j ∈ Finset.range (k+1), |C i j| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨A * B,?_⟩
  intro f hf
  refine h f B (Finset.sum_nonneg (fun i _ ↦ hn i)) ?_
  intro i hi j hj z hz
  refine ((hC i j f hf z hz).trans (le_abs_self _)).trans ?_
  exact (Finset.single_le_sum (f := fun j ↦ |C i j|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (Finset.single_le_sum (fun i _ ↦ hn i) hi)

end KAWA
