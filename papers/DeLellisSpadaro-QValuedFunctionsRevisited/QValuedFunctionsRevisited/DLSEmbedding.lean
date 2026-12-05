module

public import QValuedFunctionsRevisited.DLSRealOrdering
public import QValuedFunctionsRevisited.AlmgrenDirections
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Almgren's finite-dimensional embedding

The two metric estimates in Theorem 2.1 of De Lellis–Spadaro. Groups of
coordinates record scalar sheet projections in increasing order. A single
direction separating all Q² differences controls the inverse Lipschitz
constant.
-/

public section
noncomputable section
namespace BoundaryMinimizers
open Set Metric
open scoped RealInnerProductSpace
attribute [local instance] matchingMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q : ℕ}

private def orderProjection (e : E) (s : Sym E Q) : Equiv.Perm (Fin Q) :=
  Tuple.sort (fun i => ⟪sheets s i, e⟫)

/-- Scalar sheet projections in increasing order. -/
def projectionBlock (e : E) (s : Sym E Q) : EuclideanSpace ℝ (Fin Q) :=
  WithLp.toLp 2 (fun i => ⟪sheets s (orderProjection e s i), e⟫)

private theorem monotone_block (e : E) (s : Sym E Q) : Monotone (projectionBlock e s) :=
  Tuple.monotone_sort (fun i => ⟪sheets s i, e⟫)

/-- Sorting the pushforward multiset gives the same block, independently of its enumeration. -/
theorem sortedReal_map_inner (e : E) (s : Sym E Q) :
    sortedReal (Sym.map (fun v : E => ⟪v,e⟫) s) = projectionBlock e s := by
  let f := fun v : E => ⟪v,e⟫
  let σ := orderProjection e s
  have hem : (List.ofFn (projectionBlock e s) : Multiset ℝ) = (Sym.map f s).val := by
    change (List.ofFn ((f ∘ sheets s) ∘ σ) : Multiset ℝ) = Multiset.map f s.val
    rw [Multiset.coe_eq_coe.mpr (σ.ofFn_comp_perm _),← List.map_ofFn,← Multiset.map_coe,ofFn_sheets]
  have hp := Multiset.coe_eq_coe.mp ((ofFn_sortedReal (Sym.map f s)).trans hem.symm)
  exact WithLp.ofLp_injective _ (List.ofFn_inj.mp (hp.eq_of_pairwise'
    (monotone_sortedReal _).sortedLE_ofFn.pairwise (monotone_block e s).sortedLE_ofFn.pairwise))

private theorem projectionBlock_dist_le (e : sphere (0 : E) 1) (s t : Sym E Q) :
    dist (projectionBlock (e : E) s) (projectionBlock (e : E) t) ≤ matchingDist s t := by
  obtain ⟨p, hp⟩ := matchingDist_attained s t
  let σ := orderProjection (e : E) s
  let τ := orderProjection (e : E) t
  let q := σ.trans (p.trans τ.symm)
  have hre := sorted_sq_dist_sum_le (monotone_block (e : E) s) (monotone_block (e : E) t) q
  rw [PiLp.dist_eq_of_L2, hp]
  apply Real.sqrt_le_sqrt
  refine hre.trans ?_
  have hnorm := mem_sphere_zero_iff_norm.mp e.property
  calc
    _ ≤ ∑ i, dist (sheets s (σ i)) (sheets t (p (σ i)))^2 := by
      apply Finset.sum_le_sum
      intro i _
      change dist ⟪sheets s (σ i), (e : E)⟫ ⟪sheets t (τ (q i)), (e : E)⟫^2 ≤ _
      simp only [q, Equiv.trans_apply, Equiv.apply_symm_apply]
      apply pow_le_pow_left₀ dist_nonneg
      rw [Real.dist_eq, ← inner_sub_left, dist_eq_norm]
      simpa [hnorm] using abs_real_inner_le_norm (sheets s (σ i) - sheets t (p (σ i))) (e : E)
    _ = _ := Equiv.sum_comp σ (fun i => dist (sheets s i) (sheets t (p i))^2)

theorem projectionBlock_dist_lower (s t : Sym E Q) (e : E) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i j, a * ‖sheets s i - sheets t j‖ ≤ |⟪sheets s i - sheets t j, e⟫|) :
    a * matchingDist s t ≤ dist (projectionBlock e s) (projectionBlock e t) := by
  let σ := orderProjection e s
  let τ := orderProjection e t
  have label (u : Sym E Q) (p : Equiv.Perm (Fin Q)) :
      (List.ofFn (sheets u ∘ p) : Multiset E) = u.val :=
    (Multiset.coe_eq_coe.mpr (p.ofFn_comp_perm _)).trans (ofFn_sheets _)
  refine (mul_le_mul_of_nonneg_left (matchingDist_le_pairingCost _ _ (label s σ) (label t τ)) ha).trans ?_
  rw [pairingCost_eq, PiLp.dist_eq_of_L2]
  calc
    _ = Real.sqrt (∑ i, (a * dist (sheets s (σ i)) (sheets t (τ i)))^2) := by
      simp_rw [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
      rfl
    _ ≤ _ := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ (mul_nonneg ha dist_nonneg)
      change _ ≤ dist ⟪sheets s (σ i),e⟫ ⟪sheets t (τ i),e⟫
      rw [dist_eq_norm, Real.dist_eq, ← inner_sub_left]
      exact h _ _

/-- The embedding and both Lipschitz estimates in DLS Theorem 2.1(i),(ii).
The dimension N and inverse constant C are chosen before the configurations s,t. -/
theorem almgren_bilipschitz_embedding (Q n : ℕ) [NeZero Q] [NeZero n] :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∃ ξ : Sym (EuclideanSpace ℝ (Fin n)) Q → EuclideanSpace ℝ (Fin N),
      Function.Injective ξ ∧ LipschitzWith 1 ξ ∧
      ∀ s t, matchingDist s t ≤ C * dist (ξ s) (ξ t) := by
  classical
  let Z := EuclideanSpace ℝ (Fin n)
  obtain ⟨a,ha,Λ,hΛ⟩ := exists_finset_directions Z (Fin Q × Fin Q)
  obtain ⟨e₀,he₀,_⟩ := hΛ (fun _ => 0)
  let M := Real.sqrt (Fintype.card Λ)
  have hM : 0 < M := Real.sqrt_pos.mpr (by rw [Fintype.card_coe]; exact_mod_cast (Finset.card_pos.mpr ⟨e₀,he₀⟩ : 0 < Λ.card))
  let V := PiLp 2 (fun _ : Λ => EuclideanSpace ℝ (Fin Q))
  let blocks (s : Sym Z Q) : V := WithLp.toLp 2 fun e : Λ => projectionBlock (e.1 : Z) s
  have hnn (s t : Sym Z Q) : 0 ≤ matchingDist s t := (show 0 ≤ dist s t from dist_nonneg)
  have upper (s t : Sym Z Q) : dist (blocks s) (blocks t) ≤ M * matchingDist s t := calc
    _ = Real.sqrt (∑ e : Λ, dist (projectionBlock (e.1 : Z) s) (projectionBlock (e.1 : Z) t)^2) :=
      PiLp.dist_eq_of_L2 _ _
    _ ≤ Real.sqrt (∑ _e : Λ, matchingDist s t ^ 2) := by
      apply Real.sqrt_le_sqrt
      exact Finset.sum_le_sum fun e _ => pow_le_pow_left₀ dist_nonneg (projectionBlock_dist_le e.1 s t) _
    _ = _ := by simp [M, Real.sqrt_mul, Real.sqrt_sq (hnn s t)]
  have lower (s t : Sym Z Q) : a * matchingDist s t ≤ dist (blocks s) (blocks t) := by
    obtain ⟨e, he, hproj⟩ := hΛ (fun k => sheets s k.1 - sheets t k.2)
    exact (projectionBlock_dist_lower s t (e : Z) ha.le (fun i j => hproj (i,j))).trans
      (PiLp.dist_apply_le (blocks s) (blocks t) ⟨e,he⟩)
  let B := stdOrthonormalBasis ℝ V
  let ξ (s : Sym Z Q) := B.repr (M⁻¹ • blocks s)
  have hdist (s t : Sym Z Q) : dist (ξ s) (ξ t) = M⁻¹ * dist (blocks s) (blocks t) := by
    change dist (B.repr _) (B.repr _) = _
    rw [B.repr.dist_map, dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM)]
  have hInv (s t : Sym Z Q) : matchingDist s t ≤ M/a * dist (ξ s) (ξ t) := by
    rw [hdist]
    calc
      _ ≤ (dist (blocks s) (blocks t))/a := (le_div_iff₀ ha).mpr (by simpa [mul_comm] using lower s t)
      _ = _ := by field_simp
  refine ⟨_,M/a,div_pos hM ha,ξ,?_,?_,hInv⟩
  · intro s t h
    apply eq_of_matchingDist_zero
    apply le_antisymm _ (hnn s t)
    have hi := hInv s t
    rw [h, dist_self, mul_zero] at hi
    exact hi
  · apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [hdist, NNReal.coe_one, one_mul]
    calc
      _ ≤ M⁻¹ * (M * matchingDist s t) := mul_le_mul_of_nonneg_left (upper s t) (inv_nonneg.mpr hM.le)
      _ = dist s t := by rw [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]; rfl

end BoundaryMinimizers
