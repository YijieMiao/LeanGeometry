module

public import LeanWorkspace.KAWA.FiberJacobian
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The canonical line of a complex manifold in local frames

The fiber consists of top-degree alternating complex covectors on the
complex tangent space. Evaluation in the coordinate tangent basis gives
the usual determinant multiplier, analytic on each chart overlap.
-/

public section
namespace KAWA

open Set Filter Function IsManifold Module
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))

/-- Top-degree alternating complex covectors, the fiber of the canonical bundle. -/
abbrev CanonicalLine (n : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace V(n) X] (p : X) :=
  TangentSpace I(n) p [⋀^Fin n]→ₗ[ℂ] ℂ

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  {a b c : OpenPartialHomeomorph X V(n)} {p : X}

/-- Multiplier for the coefficient in chart a of the coordinate volume form from b.
The transition law is used on the intersection of their sources. -/
@[expose] noncomputable def canonicalTransition (a b : OpenPartialHomeomorph X V(n)) (p : X) : ℂ :=
  LinearMap.det (fderiv ℂ (b ∘ a.symm) (a p)).toLinearMap

/-- The determinant of a composite change of charts. -/
theorem canonicalTransition_mul (ha : a ∈ maximalAtlas I(n) ω X)
    (hb : b ∈ maximalAtlas I(n) ω X) (hc : c ∈ maximalAtlas I(n) ω X)
    (hx : p ∈ a.source) (hy : p ∈ b.source) (hz : p ∈ c.source) :
    canonicalTransition a b p * canonicalTransition b c p = canonicalTransition a c p := by
  have h1 := (analytic_maximal_transition ha hb hx hy).differentiableAt (by simp)
  have h2 := (analytic_maximal_transition hb hc hy hz).differentiableAt (by simp)
  have he : b p = (b ∘ a.symm) (a p) := by rw [Function.comp_apply, a.left_inv hx]
  have ht : c ∘ a.symm =ᶠ[𝓝 (a p)] (c ∘ b.symm) ∘ (b ∘ a.symm) := by
    have hm : a.symm (a p) ∈ b.source := by rwa [a.left_inv hx]
    filter_upwards [(a.continuousAt_symm (a.map_source hx)).tendsto.eventually
      (b.open_source.eventually_mem hm)] with t hv
    simp only [Function.comp_apply, b.left_inv hv]
  rw [he] at h2
  unfold canonicalTransition
  rw [ht.fderiv_eq (𝕜 := ℂ), fderiv_comp _ h2 h1, ← he, mul_comm, ← LinearMap.det_comp]
  rfl

omit [ChartedSpace V(n) X] in
theorem canonicalTransition_self (hx : p ∈ a.source) : canonicalTransition a a p = 1 := by
  have he : a ∘ a.symm =ᶠ[𝓝 (a p)] id :=
    (a.open_target.eventually_mem (a.map_source hx)).mono fun _ ht ↦ a.right_inv ht
  rw [canonicalTransition, he.fderiv_eq (𝕜 := ℂ), fderiv_id]
  exact LinearMap.det_id

theorem canonicalTransition_analytic (ha : a ∈ maximalAtlas I(n) ω X)
    (hb : b ∈ maximalAtlas I(n) ω X) (hx : p ∈ a.source) (hy : p ∈ b.source) :
    ContMDiffAt I(n) 𝓘(ℂ, ℂ) ω (canonicalTransition a b) p := by
  have hd := (analytic_maximal_transition ha hb hx hy).fderiv_right (m := ω) (by simp)
  have ht : ContDiffAt ℂ ω
      (fun s ↦ LinearMap.det (fderiv ℂ (b ∘ a.symm) s).toLinearMap) (a p) := by
    simp only [← LinearMap.det_toMatrix', Matrix.det_apply']
    refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ ?_)
    exact contDiffAt_pi.mp (hd.clm_apply (contDiffAt_const (c := Pi.single i 1))) (σ i)
  exact ht.comp_contMDiffAt (contMDiffAt_of_mem_maximalAtlas ha hx)

@[expose] noncomputable def canonicalCenterBasis (n : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace V(n) X] (p : X) : Basis (Fin n) ℂ (TangentSpace I(n) p) :=
  (Pi.basisFun ℂ (Fin n)).map (tangentSpaceCastModel I(n) p).symm.toLinearEquiv

/-- Coefficient of a top covector in a chart, used on that chart's source. -/
@[expose] noncomputable def canonicalCoeff (a : OpenPartialHomeomorph X V(n))
    (p : X) (A : CanonicalLine n X p) : ℂ :=
  canonicalTransition a (chartAt V(n) p) p * A (canonicalCenterBasis n p)

/-- The coordinate frame dz₁ ∧ ... ∧ dzₙ, used on the source of a. -/
@[expose] noncomputable def canonicalFrame (a : OpenPartialHomeomorph X V(n)) (p : X) :
    CanonicalLine n X p :=
  canonicalTransition (chartAt V(n) p) a p • (canonicalCenterBasis n p).det

/-- The coefficient is literal evaluation on the coordinate tangent vectors.
Changing coordinates into the distinguished chart models the tangent space. -/
theorem canonicalCoeff_eval (a : OpenPartialHomeomorph X V(n)) (p : X) (A : CanonicalLine n X p) :
    canonicalCoeff a p A =
      A (fun i ↦ (tangentSpaceCastModel I(n) p).symm
        ((fderiv ℂ (chartAt V(n) p ∘ a.symm) (a p)) (Pi.single i 1))) := by
  let D := (fderiv ℂ (chartAt V(n) p ∘ a.symm) (a p)).toLinearMap
  let b := Pi.basisFun ℂ (Fin n)
  let L := (tangentSpaceCastModel I(n) p).symm.toLinearEquiv
  unfold canonicalCoeff
  conv_rhs => rw [AlternatingMap.eq_smul_basis_det (canonicalCenterBasis n p) A]
  rw [smul_apply, smul_eq_mul, mul_comm]
  apply congrArg (_ * ·)
  simp only [← Pi.basisFun_apply]
  change LinearMap.det D = (b.map L).det (fun i ↦ L (D (b i)))
  rw [Basis.det_map]
  have he : L.symm ∘ (fun i ↦ L (D (b i))) = D ∘ b :=
    funext fun i ↦ L.symm_apply_apply _
  rw [he, Basis.det_comp, Basis.det_self, mul_one]

variable [IsManifold I(n) ω X]

theorem canonicalCoeff_change (ha : a ∈ maximalAtlas I(n) ω X)
    (hb : b ∈ maximalAtlas I(n) ω X) (hx : p ∈ a.source) (hy : p ∈ b.source)
    (A : CanonicalLine n X p) :
    canonicalCoeff a p A = canonicalTransition a b p * canonicalCoeff b p A := by
  rw [canonicalCoeff, canonicalCoeff, ← mul_assoc,
    canonicalTransition_mul ha hb (chart_mem_maximalAtlas _) hx hy (mem_chart_source _ _)]

theorem canonicalCoeff_frame (ha : a ∈ maximalAtlas I(n) ω X)
    (hb : b ∈ maximalAtlas I(n) ω X) (hx : p ∈ a.source) (hy : p ∈ b.source) :
    canonicalCoeff a p (canonicalFrame b p) = canonicalTransition a b p := by
  rw [canonicalCoeff, canonicalFrame, smul_apply, Basis.det_self, smul_eq_mul, mul_one,
    canonicalTransition_mul ha (chart_mem_maximalAtlas _) hb hx (mem_chart_source _ _) hy]

/-- Fiberwise complex linear coordinates on the canonical line, with inverse
sending the scalar one to the actual coordinate volume form. -/
@[expose] noncomputable def canonicalCoordinates (ha : a ∈ maximalAtlas I(n) ω X)
    (hx : p ∈ a.source) : CanonicalLine n X p ≃ₗ[ℂ] ℂ where
  toFun := canonicalCoeff a p
  invFun := fun c ↦ c • canonicalFrame a p
  map_add' A B := by simp only [canonicalCoeff, add_apply, mul_add]
  map_smul' c A := by
    simp only [canonicalCoeff, smul_apply, RingHom.id_apply, smul_eq_mul, mul_left_comm]
  left_inv A := by
    dsimp only
    rw [canonicalCoeff, canonicalFrame, smul_smul, mul_right_comm,
      canonicalTransition_mul ha (chart_mem_maximalAtlas _) ha hx (mem_chart_source _ _) hx,
      canonicalTransition_self hx, one_mul]
    exact (AlternatingMap.eq_smul_basis_det _ _).symm
  right_inv c := by
    dsimp only
    have he := canonicalCoeff_frame ha ha hx hx
    rw [canonicalTransition_self hx] at he
    rw [canonicalCoeff] at he ⊢
    rw [smul_apply, smul_eq_mul, mul_left_comm, he, mul_one]

theorem canonicalCoordinates_apply (ha : a ∈ maximalAtlas I(n) ω X)
    (hx : p ∈ a.source) (A : CanonicalLine n X p) :
    canonicalCoordinates ha hx A = canonicalCoeff a p A := rfl

theorem canonicalCoordinates_symm_apply (ha : a ∈ maximalAtlas I(n) ω X)
    (hx : p ∈ a.source) (c : ℂ) :
    (canonicalCoordinates ha hx).symm c = c • canonicalFrame a p := rfl

end KAWA
