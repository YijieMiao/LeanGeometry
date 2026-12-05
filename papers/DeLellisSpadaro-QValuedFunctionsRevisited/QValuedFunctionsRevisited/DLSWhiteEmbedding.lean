module

public import QValuedFunctionsRevisited.DLSEmbedding
public import QValuedFunctionsRevisited.Lift
import QValuedFunctionsRevisited.DLSIntervalSelection

/-! # White's embedding of Q-valued configurations

Corollary 2.2 of De Lellis–Spadaro. Each separating direction is completed to an
orthonormal basis. Parseval's identity then gives an exact distance from a fixed
configuration throughout a neighborhood, including when projections coincide.
-/

public section
noncomputable section
namespace BoundaryMinimizers
open Set Metric Filter
open scoped Topology RealInnerProductSpace
attribute [local instance] matchingMetric

private abbrev LabelSpace (Q : ℕ) (E : Type*) := PiLp 2 (fun _ : Fin Q => E)

variable {Q : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def coordinates (e : E) (x : LabelSpace Q E) : EuclideanSpace ℝ (Fin Q) :=
  WithLp.toLp 2 (fun i => ⟪x i,e⟫)

private theorem projection_labels (e : E) (x : LabelSpace Q E) :
    Sym.map (fun v : E => ⟪v,e⟫) (forgetLabels x) = forgetLabels (coordinates e x) := by
  apply Subtype.ext
  change Multiset.map _ (List.ofFn x.ofLp : Multiset E) =
    (List.ofFn ((fun v : E => ⟪v,e⟫) ∘ x.ofLp) : Multiset ℝ)
  rw [Multiset.map_coe,List.map_ofFn]

private theorem block_dist_le (e : E) (x y : LabelSpace Q E) :
    dist (projectionBlock e (forgetLabels x)) (projectionBlock e (forgetLabels y)) ≤
      dist (coordinates e x) (coordinates e y) := by
  simp_rw [← sortedReal_map_inner,projection_labels,sortedReal_isometry.dist_eq]
  simpa using forgetLabels_lipschitz.dist_le_mul (coordinates e x) (coordinates e y)

private theorem block_dist_eventually (e : E) (x : LabelSpace Q E) :
    ∀ᶠ y in 𝓝 x, dist (projectionBlock e (forgetLabels y)) (projectionBlock e (forgetLabels x)) =
      dist (coordinates e y) (coordinates e x) := by
  simp_rw [← sortedReal_map_inner,projection_labels,sortedReal_isometry.dist_eq]
  apply eventually_matchingDist_eq_pairingCost (g := fun y : LabelSpace Q E => (coordinates e y).ofLp)
  · intro y; rfl
  · apply continuousAt_pi.mpr
    intro i
    exact ((PiLp.continuous_apply 2 _ i).inner continuous_const).continuousAt

private def basisBlock {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (s : Sym E Q) : LabelSpace n (EuclideanSpace ℝ (Fin Q)) :=
  WithLp.toLp 2 (fun j => projectionBlock (b j) s)

private theorem label_dist_sq {V : Type*} [NormedAddCommGroup V] {m : ℕ} (a b : LabelSpace m V) :
    dist a b ^ 2 = ∑ i, dist (a i) (b i)^2 := by
  rw [PiLp.dist_eq_of_L2,Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]

private theorem sum_coordinates {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (x y : LabelSpace Q E) :
    ∑ j, dist (coordinates (b j) x) (coordinates (b j) y)^2 = dist x y^2 := by
  rw [label_dist_sq x y]
  simp_rw [fun j => label_dist_sq (coordinates (b j) x) (coordinates (b j) y)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  change ∑ j, dist ⟪x i,b j⟫ ⟪y i,b j⟫^2 = dist (x i) (y i)^2
  simp_rw [dist_eq_norm,← inner_sub_left]
  exact b.sum_sq_norm_inner_left _

private theorem basis_dist_le {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (x y : LabelSpace Q E) :
    dist (basisBlock b (forgetLabels x)) (basisBlock b (forgetLabels y)) ≤ dist x y := by
  rw [PiLp.dist_eq_of_L2]
  apply Real.sqrt_le_iff.mpr ⟨dist_nonneg,?_⟩
  rw [← sum_coordinates b x y]
  exact Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ dist_nonneg (block_dist_le (b j) x y) 2)

private theorem basis_dist_eventually {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (x : LabelSpace Q E) :
    ∀ᶠ y in 𝓝 x, dist (basisBlock b (forgetLabels y)) (basisBlock b (forgetLabels x)) = dist y x := by
  filter_upwards [Filter.eventually_all.mpr (fun j => block_dist_eventually (b j) x)] with y hy
  rw [PiLp.dist_eq_of_L2]
  change Real.sqrt (∑ j, dist (projectionBlock (b j) (forgetLabels y))
    (projectionBlock (b j) (forgetLabels x))^2) = _
  simp_rw [hy]
  rw [sum_coordinates, Real.sqrt_sq dist_nonneg]

private theorem basis_with_direction {n : ℕ} [NeZero n] (e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)), b 0 = e := by
  let v := fun _ : Fin n => e.val
  let S : Set (Fin n) := {0}
  have h : Orthonormal ℝ (S.domRestrict v) := by
    apply orthonormal_subsingleton_iff.mpr
    intro i
    exact mem_sphere_zero_iff_norm.mp e.prop
  obtain ⟨b,hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b,hb 0 (mem_singleton 0)⟩

private def labels (s : Sym E Q) : LabelSpace Q E := WithLp.toLp 2 (sheets s)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem forget_own_labels (s : Sym E Q) : forgetLabels (labels s) = s :=
  Subtype.ext (ofFn_sheets _)

omit [InnerProductSpace ℝ E] in
private theorem closest_labels (s t : Sym E Q) :
    ∃ y : LabelSpace Q E, forgetLabels y = t ∧ dist y (labels s) = matchingDist s t := by
  obtain ⟨p,hp⟩ := matchingDist_attained s t
  refine ⟨WithLp.toLp 2 (sheets t ∘ p),
    Subtype.ext ((Multiset.coe_eq_coe.mpr (p.ofFn_comp_perm _)).trans (ofFn_sheets t)),?_⟩
  rw [dist_comm,PiLp.dist_eq_of_L2,hp]
  rfl

private theorem projectionBlock_smul_nonneg (e : E) (s : Sym E Q) {h : ℝ} (hh : 0≤h) :
    projectionBlock e (dilate h s) = h • projectionBlock e s := by
  let T := s.map (fun v : E => ⟪v,e⟫)
  let v := sortedReal T
  have hm : Monotone (fun i => h * v i) := fun _ _ hij =>
    mul_le_mul_of_nonneg_left (monotone_sortedReal T hij) hh
  have he : (List.ofFn (fun i => h*v i) : Multiset ℝ) =
      ((dilate h s).map (fun u : E => ⟪u,e⟫)).val := by
    rw [List.ofFn_comp' (fun i => v i) (h*·)]
    change Multiset.map (h*·) (List.ofFn (sortedReal T) : Multiset ℝ) = _
    rw [ofFn_sortedReal]
    change Multiset.map _ (Multiset.map _ s.val) = Multiset.map _ (Multiset.map _ s.val)
    rw [Multiset.map_map,Multiset.map_map]
    congr 1; funext x
    simp [real_inner_smul_left]
  rw [←sortedReal_map_inner,←sortedReal_map_inner]
  have hp := Multiset.coe_eq_coe.mp ((ofFn_sortedReal _).trans he.symm)
  exact WithLp.ofLp_injective _ (List.ofFn_inj.mp
    (hp.eq_of_pairwise' (monotone_sortedReal _).sortedLE_ofFn.pairwise hm.sortedLE_ofFn.pairwise))

/-- DLS Corollary 2.2 (B. White). One nonexpansive bi-Lipschitz embedding has exact
distances from every fixed configuration throughout a neighborhood, and commutes with nonnegative dilations. -/
theorem white_bilipschitz_embedding_conic (Q n : ℕ) [NeZero Q] [NeZero n] :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∃ ξ : Sym (EuclideanSpace ℝ (Fin n)) Q → EuclideanSpace ℝ (Fin N),
      Function.Injective ξ ∧ LipschitzWith 1 ξ ∧
      (∀ s t, matchingDist s t ≤ C * dist (ξ s) (ξ t)) ∧
      (∀ s, ∃ δ > (0 : ℝ), ∀ t, matchingDist s t < δ → dist (ξ s) (ξ t) = matchingDist s t) ∧
      (∀ (h : ℝ), 0 ≤ h → ∀ s, ξ (dilate h s) = h • ξ s) := by
  classical
  let Z := EuclideanSpace ℝ (Fin n)
  obtain ⟨a,ha,Λ,hΛ⟩ := exists_finset_directions Z (Fin Q × Fin Q)
  obtain ⟨e₀,he₀,_⟩ := hΛ (fun _ => 0)
  choose b hb using fun k : Λ => basis_with_direction k.val
  let M := Real.sqrt (Fintype.card Λ)
  have hM : 0 < M := Real.sqrt_pos.mpr (by
    rw [Fintype.card_coe]; exact_mod_cast (Finset.card_pos.mpr ⟨e₀,he₀⟩ : 0 < Λ.card))
  let V := PiLp 2 (fun _ : Λ => LabelSpace n (EuclideanSpace ℝ (Fin Q)))
  let W (s : Sym Z Q) : V := WithLp.toLp 2 (fun k : Λ => basisBlock (b k) s)
  have sum_constant (r : ℝ) (hr : 0 ≤ r) : Real.sqrt (∑ _k : Λ, r^2) = M*r := by
    simp [M,Real.sqrt_mul, Real.sqrt_sq hr]
  have upper (s t : Sym Z Q) : dist (W s) (W t) ≤ M*matchingDist s t := by
    obtain ⟨y,hy,hd⟩ := closest_labels s t
    rw [PiLp.dist_eq_of_L2,←sum_constant (matchingDist s t) (show 0 ≤ dist s t from dist_nonneg)]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro k _
    apply pow_le_pow_left₀ dist_nonneg
    simpa only [forget_own_labels,hy,dist_comm (labels s),hd] using basis_dist_le (b k) (labels s) y
  have lower (s t : Sym Z Q) : a*matchingDist s t ≤ dist (W s) (W t) := by
    obtain ⟨e,he,hproj⟩ := hΛ (fun k => sheets s k.1 - sheets t k.2)
    let k : Λ := ⟨e,he⟩
    have h := projectionBlock_dist_lower s t (e : Z) ha.le (fun i j => hproj (i,j))
    rw [← show b k 0 = (e : Z) from hb k] at h
    exact (h.trans (PiLp.dist_apply_le (basisBlock (b k) s) (basisBlock (b k) t) 0)).trans
      (PiLp.dist_apply_le (W s) (W t) k)
  have local_dist (s : Sym Z Q) : ∃ δ > (0:ℝ), ∀ t, matchingDist s t < δ →
      dist (W s) (W t) = M*matchingDist s t := by
    have hE := Filter.eventually_all.mpr (fun k : Λ => basis_dist_eventually (b k) (labels s))
    obtain ⟨δ,hδ,H⟩ := Metric.mem_nhds_iff.mp hE
    refine ⟨δ,hδ,fun t ht => ?_⟩
    obtain ⟨y,hy,hd⟩ := closest_labels s t
    have hclose := H (show y ∈ ball (labels s) δ by simpa [mem_ball,hd] using ht)
    have hcoord (k : Λ) : dist (basisBlock (b k) t) (basisBlock (b k) s) = matchingDist s t := by
      simpa only [hy,forget_own_labels,hd] using hclose k
    rw [dist_comm,PiLp.dist_eq_of_L2,←sum_constant (matchingDist s t) (show 0 ≤ dist s t from dist_nonneg)]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => congrArg (fun r : ℝ => r^2) (hcoord k))
  let B := stdOrthonormalBasis ℝ V
  let ξ (s : Sym Z Q) := B.repr (M⁻¹ • W s)
  have hdist (s t : Sym Z Q) : dist (ξ s) (ξ t) = M⁻¹ * dist (W s) (W t) := by
    change dist (B.repr _) (B.repr _) = _
    rw [B.repr.dist_map, dist_smul₀, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hM)]
  have hinv (s t : Sym Z Q) : matchingDist s t ≤ M/a * dist (ξ s) (ξ t) := by
    rw [hdist]
    calc
      _ ≤ dist (W s) (W t)/a := (le_div_iff₀ ha).mpr (by simpa [mul_comm] using lower s t)
      _ = _ := by field_simp
  refine ⟨_,M/a,div_pos hM ha,ξ,?_,?_,hinv,?_,?_⟩
  · intro s t h
    apply eq_of_matchingDist_zero
    exact le_antisymm (by simpa [h] using hinv s t) (show 0 ≤ dist s t from dist_nonneg)
  · apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [hdist,NNReal.coe_one,one_mul]
    calc
      _ ≤ M⁻¹*(M*matchingDist s t) := mul_le_mul_of_nonneg_left (upper s t) (inv_nonneg.mpr hM.le)
      _ = dist s t := by rw [← mul_assoc,inv_mul_cancel₀ hM.ne',one_mul]; rfl
  · intro s
    obtain ⟨δ,hδ,h⟩ := local_dist s
    exact ⟨δ,hδ,fun t ht => by rw [hdist,h t ht,←mul_assoc,inv_mul_cancel₀ hM.ne',one_mul]⟩

  · intro h hh s
    have hW : W (dilate h s) = h • W s := by
      apply WithLp.ofLp_injective 2; funext k
      apply WithLp.ofLp_injective 2; funext j
      exact projectionBlock_smul_nonneg _ _ hh
    dsimp only [ξ]
    rw [hW,smul_comm,map_smul]

/-- DLS Corollary 2.2 (B. White). One nonexpansive bi-Lipschitz embedding has exact
distances from every fixed configuration throughout a neighborhood of that configuration. -/
theorem white_bilipschitz_embedding (Q n : ℕ) [NeZero Q] [NeZero n] :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∃ ξ : Sym (EuclideanSpace ℝ (Fin n)) Q → EuclideanSpace ℝ (Fin N),
      Function.Injective ξ ∧ LipschitzWith 1 ξ ∧
      (∀ s t, matchingDist s t ≤ C * dist (ξ s) (ξ t)) ∧
      ∀ s, ∃ δ > (0 : ℝ), ∀ t, matchingDist s t < δ → dist (ξ s) (ξ t) = matchingDist s t := by
  obtain ⟨N,C,hC,ξ,hinj,hLip,hinv,hlocal,_⟩ := white_bilipschitz_embedding_conic Q n
  exact ⟨N,C,hC,ξ,hinj,hLip,hinv,hlocal⟩

end BoundaryMinimizers
