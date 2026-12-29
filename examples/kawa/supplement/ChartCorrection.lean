module

public import LeanGeometry.KahlerRicciFlow.HeatConstruction
import all LeanGeometry.KahlerRicciFlow.HeatFreezing

/-!
# Summing cutoff errors in the zero-initial chart graph

The local solvers in the Euclidean supplement are existential. Gluing
must not require a linear or even a continuous choice of local solutions.
Iterate bounded corrections in the complete space of potentials.
-/

public section
namespace KAWA
open Set Filter LeanGeometry
open scoped Topology Manifold ContDiff
set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1700000

private theorem correct_source {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ y, ∃ x, ‖x‖ ≤ C * ‖y‖ ∧ ‖y - T x‖ ≤ r * ‖y‖) :
    Function.Surjective T := by
  choose G hG hd using h
  intro y
  let v : ℕ → E := Nat.rec 0 (fun _ x ↦ x + G (y - T x))
  have hv (k : ℕ) : v (k+1) = v k + G (y - T (v k)) := rfl
  have err (k : ℕ) : ‖y - T (v k)‖ ≤ r^k * ‖y‖ := by
    induction k with
    | zero =>
      have hz : v 0 = 0 := rfl
      simp [hz]
    | succ k ih =>
      rw [hv, map_add, ← sub_sub,pow_succ',mul_assoc]
      exact (hd _).trans (mul_le_mul_of_nonneg_left ih hr)
  have hv' (k : ℕ) : dist (v k) (v (k+1)) ≤ C * ‖y‖ * r^k := by
    rw [hv,dist_self_add_right]
    exact (hG _).trans ((mul_le_mul_of_nonneg_left (err k) hC).trans_eq (by ring))
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r _ hr' hv')
  have hlim : Tendsto (fun k ↦ y - T (v k)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ norm_nonneg _) err ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const ‖y‖
  have he := tendsto_nhds_unique (tendsto_const_nhds.sub (T.continuous.continuousAt.tendsto.comp hu))
    hlim
  exact ⟨u,(sub_eq_zero.mp he).symm⟩

private theorem combine_patches {E F ι R : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (T : E →L[ℝ] F) (p : R → F →ₗ[ℝ] ℝ)
    (hp : ∀ f, (∀ x, p x f = 0) → f = 0)
    (ρ : ι → R → ℝ) (hρ : ∀ x, ∑ i, ρ i x = 1)
    (C r : ι → ℝ) (hc : ∀ i, 0 ≤ C i) (hr : ∀ i, 0 ≤ r i)
    (hs : ∑ i, r i < 1)
    (hl : ∀ i, ∀ f : F, ∃ u : E, ∃ d : F, ‖u‖ ≤ C i * ‖f‖ ∧ ‖d‖ ≤ r i * ‖f‖ ∧
      ∀ x, p x (T u) = ρ i x * p x f + p x d) : Function.Surjective T := by
  refine correct_source T (Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hc i))
    (Finset.sum_nonneg (fun i _ ↦ hr i)) hs ?_
  intro f
  choose v d hv hd he using fun i ↦ hl i f
  refine ⟨∑ i, v i, ?_,?_⟩
  · rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hv i)
  have H : T (∑ i, v i) = f + ∑ i, d i := by
    apply sub_eq_zero.mp
    apply hp
    intro x
    rw [map_sub,map_add,map_sum,map_sum,map_sum]
    simp_rw [he]
    rw [Finset.sum_add_distrib,← Finset.sum_mul,hρ,one_mul,sub_self]
  rw [H,← sub_sub,sub_self,zero_sub,norm_neg,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hd i)

local notation "J" => (Icc (0 : ℝ) 1)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
  {α S : ℝ} {w : ℝ → ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "P" => ChartPoints s K
local notation "D" => (potentialDomain s e K U α)
local notation "G" => (chartForcing s e K α)
local notation "H" => (chartPieces s K α)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "π" => (chartPoint (s := s) (K := K) e)


/-- Solve on the full time interval using bounded local contributions with
summably small cutoff errors on each frozen slice. Bounds may vary between
slices. No coherence of the choices for different data is required. -/
theorem SmoothMetricFamily.exists_heat_equiv_of_cutoffs (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hα : 0 < α) (hl : α < 1)
    {ι : Type*} [Fintype ι] (ρ : ι → X → ℝ) (hρ : ∀ x, ∑ i, ρ i x = 1)
    (hloc : ∀ a : ↥J, ∃ C r : ι → ℝ,
      (∀ i, 0 ≤ C i) ∧ (∀ i, 0 ≤ r i) ∧ (∑ i, r i < 1) ∧
      ∀ i, ∀ f : ↥G, ∃ u : ↥D, ∃ d : ↥G,
        ‖u‖ ≤ C i * ‖f‖ ∧ ‖d‖ ≤ r i * ‖f‖ ∧
        ∀ p : P, chartHeat (fun q ↦ metricMatrix (w a.val) (e q.1) q.2.val.2) u p =
          ρ i (π p).1 * f.val.1 (π p) + d.val.1 (π p)) :
    ∃ F : ↥D ≃L[ℝ] ↥G, ∀ u (p : P), (F u).val.1 (π p) =
      chartHeat (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p := by
  have := potentialDomain_complete hc hα ho hk
  refine (hw.exists_heat_operators hS hp hK hc ho hk hα hl).elim fun T h ↦ ?_
  apply hw.exists_heat_equiv hS hp hK hc ho hk hα hl
  intro a
  let p (q : P) : ↥G →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ y.val.1 (π q)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine (hloc a).elim fun C hex ↦ hex.elim fun r H' ↦ ?_
  have surj : Function.Surjective (T (a,a)) := by
    refine combine_patches (T (a,a)) p (separates hc) (fun i q ↦ ρ i (π q).1)
      (fun q ↦ hρ _) C r H'.1 H'.2.1 H'.2.2.1 ?_
    exact fun i f ↦ (H'.2.2.2 i f).elim fun u hu ↦ hu.elim fun d hd ↦
      ⟨u,d,hd.1,hd.2.1,fun q ↦ (frozen_eval T h.2 a u q).trans (hd.2.2 q)⟩
  exact fun f ↦ (surj f).elim fun u hu ↦
    ⟨u,fun q ↦ (frozen_eval T h.2 a u q).symm.trans (congrArg (p q) hu)⟩

end KAWA
