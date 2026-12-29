module

public import ProjectiveTopology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Complex projective coordinates for the incidence surface

The affine coordinate and homogeneous nonvanishing loci descend from
the punctured vector space. Compactness follows by normalizing to the
unit sphere. The vanishing of all two-by-two minors detects equality.
-/

public section
noncomputable section
namespace KAWA.Ruled
open Set Projectivization
open scoped LinearAlgebra.Projectivization Topology Manifold ContDiff
local notation "V" => (Fin 2 → ℂ)
local notation "W" => (Fin 3 → ℂ)
local notation "Q" => ℙ ℂ (Fin 2 → ℂ)
local notation "R" => ℙ ℂ (Fin 3 → ℂ)

variable {n : ℕ}
local notation "D" => {v : Fin n → ℂ // v ≠ 0}

theorem projective_t2 : T2Space (ℙ ℂ (Fin n → ℂ)) := by
  rw [t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_mk']
  have ht : {x : D × D | mk' ℂ x.1 = mk' ℂ x.2} =
      ⋂ i : Fin n, ⋂ j : Fin n, {x : D × D | x.1.val i * x.2.val j = x.1.val j * x.2.val i} := by
    ext ⟨x,y⟩
    simp only [mem_ofPred_eq, mem_iInter, mk'_eq_mk, mk_eq_mk_iff']
    constructor
    · rintro ⟨a,ha⟩ i j
      rw [← ha,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
      ring
    · intro h
      obtain ⟨j,hj⟩ := Function.ne_iff.mp y.property
      change y.val j ≠ 0 at hj
      refine ⟨x.val j / y.val j,?_⟩
      ext i : 1
      rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff hj]
      exact (h i j).symm
  rw [ht]
  have hl (i : Fin n) : Continuous (fun x : D × D ↦ x.1.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have hr (i : Fin n) : Continuous (fun x : D × D ↦ x.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq ((hl i).mul (hr j)) ((hl j).mul (hr i))

theorem projective_compact (n : ℕ) : CompactSpace (ℙ ℂ (Fin n → ℂ)) := by
  let T := Metric.sphere (0 : Fin n → ℂ) 1
  let : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have ht (v : T) : v.val ≠ 0 := by
    have h : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
    exact norm_ne_zero_iff.mp (h ▸ one_ne_zero)
  let f : T → ℙ ℂ (Fin n → ℂ) := fun v ↦ mk ℂ v.val (ht v)
  have hc : Continuous f := continuous_mk continuous_subtype_val ht
  suffices Function.Surjective f by
    exact ⟨this.range_eq ▸ isCompact_range hc⟩
  intro p
  induction p using Projectivization.ind with
  | h v hv =>
    have h₀ := norm_ne_zero_iff.mpr hv
    have h₁ : (↑‖v‖ : ℂ)⁻¹ • v ∈ T := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ h₀]
    exact ⟨⟨_,h₁⟩, (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨_,rfl⟩⟩

theorem rep_ne_mk (i : Fin n) (v : Fin n → ℂ) (hv : v ≠ 0) :
    (mk ℂ v hv).rep i ≠ 0 ↔ v i ≠ 0 := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep ℂ v hv
  simp [← ha,Units.smul_def]

theorem open_nonvanishing (i : Fin n) :
    IsOpen {p : ℙ ℂ (Fin n → ℂ) | p.rep i ≠ 0} := by
  rw [← isQuotientMap_mk'.isOpen_preimage]
  simp only [preimage_ofPred_eq,mk'_eq_mk,rep_ne_mk]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

@[expose] def ratio (i j : Fin n) (p : ℙ ℂ (Fin n → ℂ)) := p.rep i / p.rep j

theorem ratio_mk (i j : Fin n) (v : Fin n → ℂ) (hv : v ≠ 0) :
    ratio i j (mk ℂ v hv) = v i / v j := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep ℂ v hv
  simp only [ratio,← ha,Units.smul_def,Pi.smul_apply,smul_eq_mul]
  exact mul_div_mul_left _ _ a.ne_zero

theorem continuousAt_ratio (i j : Fin n) (p : ℙ ℂ (Fin n → ℂ)) (h : p.rep j ≠ 0) :
    ContinuousAt (ratio i j) p := by
  induction p using Projectivization.ind with
  | h v hv =>
    let w : D := ⟨v,hv⟩
    change ContinuousAt (ratio i j) (mk' ℂ w)
    rw [← isOpenQuotientMap_mk'.continuousAt_comp_iff,
      show ratio i j ∘ mk' ℂ = fun x : D ↦ x.val i / x.val j from
        funext fun x ↦ ratio_mk i j _ _]
    exact ((continuous_apply i).comp continuous_subtype_val).continuousAt.div
      ((continuous_apply j).comp continuous_subtype_val).continuousAt ((rep_ne_mk _ _ _).mp h)

end KAWA.Ruled
