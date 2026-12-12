module

public import LeanWorkspace.KAWA.ClosedForms

/-!
# Positive closed real (1,1) forms in KAWA §2.1

The coordinates stored in a closed form put the antiholomorphic index first.
The coefficient of i dzᵢ ∧ dżⱼ in the lecture notes is therefore the (i,j)
entry of the transpose. We verify this on arbitrary pairs of tangent vectors.
-/

public section
namespace KAWA

open Matrix Complex
open scoped ComplexOrder ContDiff Manifold

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

/-- Conjugate symmetry of the Hermitian pairing, with the first argument
antilinear. -/
theorem star_hermitian_pairing {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (u v : V) : star (star u ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ u) := by
  rw [← Matrix.star_dotProduct, Matrix.star_mulVec, hA.eq, dotProduct_mulVec]

/-- Evaluation of the coordinate wedge expression in the notes. Each term
uses dzᵢ(u) = uᵢ and dżⱼ(v) = conj vⱼ. The factor 2 and the order of the two
indices follow from conjugate symmetry. -/
theorem hermitian_wedge_eval {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (u v : V) :
    I * (∑ i, ∑ j, Aᵀ i j * (u i * star (v j) - v i * star (u j))) =
      ((2 * (star u ⬝ᵥ (A *ᵥ v)).im : ℝ) : ℂ) := by
  have hs : (∑ i, ∑ j, Aᵀ i j * (u i * star (v j) - v i * star (u j))) =
      star v ⬝ᵥ (A *ᵥ u) - star u ⬝ᵥ (A *ᵥ v) := by
    rw [dot_mulVec_eq_sum_sum, dot_mulVec_eq_sum_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [transpose_apply, Pi.star_apply]
    ring
  rw [hs, ← star_hermitian_pairing hA]
  apply Complex.ext <;>
    simp only [I_mul_re, I_mul_im, Complex.star_def, sub_re, sub_im,
      conj_re, conj_im, ofReal_re, ofReal_im] <;> ring

/-- For any Hermitian presentation of a real two-form, its positivity
test is equivalent to positive definiteness of that very matrix. -/
theorem positive_iff_posDef {B : V [⋀^Fin 2]→L[ℝ] ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (h : ∀ u v : V, B ![u,v] = 2 * (star u ⬝ᵥ (A *ᵥ v)).im) :
    (∀ v : V, v ≠ 0 → 0 < B ![v, I • v]) ↔ A.PosDef := by
  have hr (v : V) : (star v ⬝ᵥ (A *ᵥ v)).im = 0 :=
    Complex.conj_eq_iff_im.mp (star_hermitian_pairing hA v v)
  have he (v : V) : B ![v, I • v] = 2 * (star v ⬝ᵥ (A *ᵥ v)).re := by
    rw [h, mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im]
  constructor
  · intro hp
    refine PosDef.of_dotProduct_mulVec_pos hA fun v hv ↦ ?_
    rw [Complex.pos_iff]
    have hv' := hp v hv
    rw [he] at hv'
    exact ⟨(mul_pos_iff_of_pos_left zero_lt_two).mp hv', (hr v).symm⟩
  intro hp v hv
  rw [he]
  exact mul_pos zero_lt_two (Complex.pos_iff.mp (hp.dotProduct_mulVec_pos hv)).1

/-- The entire coefficient matrix is recovered from the alternating form.
Evaluating on (u,v) detects imaginary parts and (u,iv) detects real parts. -/
theorem hermitian_matrix_unique {B : V [⋀^Fin 2]→L[ℝ] ℝ}
    {A D : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ u v : V, B ![u,v] = 2 * (star u ⬝ᵥ (A *ᵥ v)).im)
    (hD : ∀ u v : V, B ![u,v] = 2 * (star u ⬝ᵥ (D *ᵥ v)).im) :
    A = D := by
  have him (u v : V) : (star u ⬝ᵥ (A *ᵥ v)).im = (star u ⬝ᵥ (D *ᵥ v)).im :=
    mul_left_cancel₀ two_ne_zero ((hA u v).symm.trans (hD u v))
  have hc (u v : V) : star u ⬝ᵥ (A *ᵥ v) = star u ⬝ᵥ (D *ᵥ v) := by
    refine Complex.ext ?_ (him u v)
    simpa only [mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im] using him u (I • v)
  refine Matrix.ext fun i j ↦ ?_
  have h := hc (Pi.single i 1) (Pi.single j 1)
  rw [Pi.star_single, star_one, single_dotProduct, one_mul, mulVec_single_one,
    single_dotProduct, one_mul, mulVec_single_one] at h
  exact h

/-- Testing positivity on the sphere is equivalent to testing all nonzero vectors,
even in dimension zero. This reduction uses real homogeneity in both arguments. -/
theorem positive_iff_sphere (B : V [⋀^Fin 2]→L[ℝ] ℝ) :
    (∀ v : V, v ≠ 0 → 0 < B ![v, I • v]) ↔
    (∀ v : ↥(Metric.sphere (0 : V) 1), 0 < B ![v.val, I • v.val]) := by
  constructor
  · intro h v
    exact h v.val (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp v.property).trans_ne
      one_ne_zero))
  intro h v hv
  let c : ℝ := ‖v‖⁻¹
  have hnorm : ‖c • v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
  have hp := h ⟨c • v, mem_sphere_zero_iff_norm.mpr hnorm⟩
  change 0 < B ![c • v, I • c • v] at hp
  have hpair : ![c • v, I • c • v] =
      fun i ↦ c • (![v, I • v] : Fin 2 → V) i := by
    funext i
    fin_cases i
    · rfl
    · exact smul_comm I c v
  rw [hpair, B.map_smul_univ (fun _ ↦ c), Fin.prod_univ_two, smul_eq_mul] at hp
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hv)
  exact (mul_pos_iff_of_pos_left (mul_pos hc hc)).mp hp

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

/-- Each local value has exactly one Hermitian coefficient matrix in the
antiholomorphic row convention. -/
theorem closedForm_existsUnique_matrix (w : ↥(closedForms n X)) (e : Chart n X)
    (z : V) (hz : z ∈ e.val.target) :
    ∃! A : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian ∧
      ∀ u v : V, w.val e z ![u,v] = 2 * (star u ⬝ᵥ (A *ᵥ v)).im := by
  obtain ⟨A, hA, ha⟩ := (w.property.2.1 e z hz).2.2
  exact ⟨A, ⟨hA, ha⟩, fun _ hb ↦ hermitian_matrix_unique hb.2 ha⟩

/-- A closed real (1,1) form is Kähler if it is positive on each nonzero
tangent vector paired with its rotation by i. -/
@[expose] def IsKahler [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, V) ω X]
    (w : ↥(closedForms n X)) : Prop :=
  ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V, v ≠ 0 → 0 < w.val e z ![v, I • v]

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- The complex derivative of an atlas transition is invertible at every overlap. -/
theorem chartTransition_invertible (e f : Chart n X) (x : X)
    (he : x ∈ e.val.source) (hf : x ∈ f.val.source) :
    (fderiv ℂ (f.val ∘ e.val.symm) (e.val x)).IsInvertible := by
  let J := 𝓘(ℂ, V)
  have hx : e.val x ∈ (J.extendCoordChange e.val f.val).source := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact ⟨x, ⟨he, hf⟩, rfl⟩
  have ho : IsOpen (J.extendCoordChange e.val f.val).source := by
    rw [J.extendCoordChange_source]
    change IsOpen (id '' _)
    rw [Set.image_id]
    exact OpenPartialHomeomorph.open_source _
  have h := J.isInvertible_fderivWithin_extendCoordChange (n := ω) (by simp)
    (IsManifold.subset_maximalAtlas e.property) (IsManifold.subset_maximalAtlas f.property) hx
  rw [fderivWithin_of_isOpen ho hx] at h
  exact h

private theorem positive_transfer (w : ↥(closedForms n X)) (e f : Chart n X) (x : X)
    (he : x ∈ e.val.source) (hf : x ∈ f.val.source)
    (h : ∀ v : V, v ≠ 0 → 0 < w.val f (f.val x) ![v, I • v]) :
    ∀ v : V, v ≠ 0 → 0 < w.val e (e.val x) ![v, I • v] := by
  intro v hv
  have hfe : e.val.symm (e.val x) ∈ f.val.source := by rwa [e.val.left_inv he]
  rw [w.property.2.2 e f _ (e.val.map_source he) hfe, e.val.left_inv he, map_smul]
  apply h
  exact (chartTransition_invertible e f x he hf).injective.ne hv |>.trans_eq (map_zero _)

/-- Positivity on the unit sphere is chart independent. The derivative need
not preserve the sphere, so first pass to the test on all nonzero vectors. -/
theorem sphere_positive_iff_of_overlap (w : ↥(closedForms n X)) (e f : Chart n X) (x : X)
    (he : x ∈ e.val.source) (hf : x ∈ f.val.source) :
    (∀ v : ↥(Metric.sphere (0 : V) 1), 0 < w.val e (e.val x) ![v.val, I • v.val]) ↔
    (∀ v : ↥(Metric.sphere (0 : V) 1), 0 < w.val f (f.val x) ![v.val, I • v.val]) := by
  rw [← positive_iff_sphere, ← positive_iff_sphere]
  exact ⟨positive_transfer w f e x hf he, positive_transfer w e f x he hf⟩

variable [CompactSpace X] [T2Space X]

/-- Kähler positivity tested only on the compact unit sphere in each chart. -/
theorem isKahler_iff_sphere (w : ↥(closedForms n X)) :
    IsKahler w ↔ ∀ (e : Chart n X) z, z ∈ e.val.target →
      ∀ v : ↥(Metric.sphere (0 : V) 1), 0 < w.val e z ![v.val, I • v.val] := by
  simp only [IsKahler, positive_iff_sphere]

/-- Matrix form of the positivity condition using the indices of `closedForms`. -/
theorem isKahler_iff_posDef (w : ↥(closedForms n X)) :
    IsKahler w ↔ ∀ (e : Chart n X) z, z ∈ e.val.target →
      ∃ A : Matrix (Fin n) (Fin n) ℂ, A.PosDef ∧
        ∀ u v : V, w.val e z ![u,v] = 2 * (star u ⬝ᵥ (A *ᵥ v)).im := by
  constructor
  · intro h e z hz
    obtain ⟨A, ⟨hA, ha⟩, _⟩ := closedForm_existsUnique_matrix w e z hz
    exact ⟨A, (positive_iff_posDef hA ha).mp (h e z hz), ha⟩
  intro h e z hz
  obtain ⟨A, hA, ha⟩ := h e z hz
  exact (positive_iff_posDef hA.isHermitian ha).mpr hA

/-- The local definition from §2.1 with the printed order of indices,
evaluating i ∑ᵢⱼ gᵢⱼ dzᵢ ∧ dżⱼ on every pair of real tangent vectors. -/
theorem isKahler_iff_coordinate_wedge (w : ↥(closedForms n X)) :
    IsKahler w ↔ ∀ (e : Chart n X) z, z ∈ e.val.target →
      ∃ g : Matrix (Fin n) (Fin n) ℂ, g.PosDef ∧ ∀ u v : V,
        (w.val e z ![u,v] : ℂ) =
          I * (∑ i, ∑ j, g i j * (u i * star (v j) - v i * star (u j))) := by
  rw [isKahler_iff_posDef]
  constructor
  · intro h e z hz
    obtain ⟨A, hA, ha⟩ := h e z hz
    refine ⟨Aᵀ, hA.transpose, fun u v ↦ ?_⟩
    rw [ha, hermitian_wedge_eval hA.isHermitian]
  intro h e z hz
  obtain ⟨g, hg, he⟩ := h e z hz
  refine ⟨gᵀ, hg.transpose, fun u v ↦ Complex.ofReal_injective ?_⟩
  rw [he, ← hermitian_wedge_eval hg.transpose.isHermitian, transpose_transpose]

variable {w b : ↥(closedForms n X)} {c : ℝ}

theorem IsKahler.add (h : IsKahler w) (k : IsKahler b) : IsKahler (w + b) :=
  fun e z hz v hv ↦ add_pos (h e z hz v hv) (k e z hz v hv)

theorem IsKahler.smul (h : IsKahler w) (hc : 0 < c) : IsKahler (c • w) :=
  fun e z hz v hv ↦ mul_pos hc (h e z hz v hv)

/-- Convexity on forms with both endpoints included, as in §2.1. -/
theorem IsKahler.convex (h : IsKahler w) (k : IsKahler b) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    IsKahler (c • w + (1 - c) • b) := by
  rcases hc.eq_or_lt with he | hp
  · simpa only [← he, sub_zero, zero_smul, one_smul, zero_add] using k
  rcases hc'.eq_or_lt with he | hp'
  · simpa only [he, sub_self, one_smul, zero_smul, add_zero] using h
  exact (h.smul hp).add (k.smul (sub_pos.mpr hp'))

end KAWA
