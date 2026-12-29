module

public import ScalarNorm
import LeanGeometry.Geometry.Kahler.GlobalPotential

/-!
# Intrinsic convergence of scalar potentials

The compact-subchart convergence of all spatial derivatives implies
convergence in every fixed-background Cᵏ norm of KAWA §2.3. The
finite cover and the comparison factor are fixed before the time.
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

open Filter
open scoped Topology

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
theorem scalarCKNorm_nonneg (b : ↥(closedForms n X)) (f : FunR) (k : ℕ) :
    0 ≤ scalarCKNorm b f k := by
  refine Finset.sum_nonneg fun _ _ ↦ Real.sSup_nonneg ?_
  rintro _ ⟨x,rfl⟩
  unfold scalarMixedSize scalarMixedAt mixedNorm
  split
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- From chartwise convergence on compact subcharts to the norm in
the statement of (3.12). The limit and all functions use the same b. -/
theorem tendsto_scalarCKNorm_sub (hb : IsKahler b) (φ : ℝ → FunR) (f : FunR) {l : Filter ℝ}
    (h : ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m (φ t ∘ e.val.symm))
        (iteratedFDeriv ℝ m (f ∘ e.val.symm)) l K)
    (k : ℕ) : Tendsto (fun t ↦ scalarCKNorm b (φ t - f) k) l (𝓝 0) := by
  obtain ⟨s,e,L,A,hL,hA,hB⟩ := scalarCKNorm_control hb k
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := ε / (A+1)
  have hd : 0 < d := div_pos hε (by positivity)
  have ha : A * d < ε := by
    rw [show d = ε / (A+1) from rfl,← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < A+1)]
    linarith
  have hsmall : ∀ᶠ t in l, ∀ i ∈ s, ∀ j ∈ Finset.range (k+1), ∀ z ∈ L i,
      ‖iteratedFDeriv ℝ j ((φ t - f) ∘ (e i).val.symm) z‖ ≤ d := by
    rw [eventually_all_finset]
    intro i _
    rw [eventually_all_finset]
    intro j _
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (h (e i) j (L i) (hL i).1 (hL i).2) d hd] with t ht z hz
    have hz' := (hL i).2 hz
    change ‖iteratedFDeriv ℝ j ((φ t ∘ (e i).val.symm) - (f ∘ (e i).val.symm)) z‖ ≤ d
    rw [iteratedFDeriv_sub_apply ((smooth_in_chart (φ t) (e i) hz').of_le (by simp))
      ((smooth_in_chart f (e i) hz').of_le (by simp)),← dist_eq_norm,dist_comm]
    exact (ht z hz).le
  filter_upwards [hsmall] with t ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (scalarCKNorm_nonneg _ _ _)]
  exact (hB _ d hd.le fun i hi j hj ↦ ht i hi j
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans_lt ha

end KAWA
