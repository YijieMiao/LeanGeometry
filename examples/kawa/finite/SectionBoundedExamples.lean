module

public import SectionBoundedSemipositive
public import LeanGeometry.Geometry.Kahler.ComponentTrace
public import LeanGeometry.Geometry.Kahler.NefTrace
public import ProductBasis
public import RuledBasis
import Mathlib.Tactic.Module

/-! # KAWA 4.12 and 4.13 for the manifolds of Examples 3.12–3.16

The argument on compact complex curves is componentwise. On the product
and the blowup the explicit Kähler cones admit linear choices of positive
representatives. All three estimates allow arbitrary initial metrics.
-/

public section
noncomputable section
namespace KAWA
open Set Filter Matrix
open scoped ContDiff Manifold Topology ENNReal ComplexOrder
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

section Curves
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω X] [T2Space X] [CompactSpace X]

/-- On a curve, a componentwise constant trace representative of a nef
class is nonnegative in each complex direction. -/
theorem curve_semipositive_of_nef (c : H11 1 X) (hc : IsNef 1 X c) :
    HasSemipositiveRepresentative 1 X c := by
  let := moduleTopology ℝ (H11 1 X)
  obtain ⟨_,b,hb,_⟩ := Set.Nonempty.of_closure
    (show (closure (kahlerCone 1 X : Set (H11 1 X))).Nonempty from ⟨c,hc⟩)
  obtain ⟨a,ha⟩ := h11_exists_representative c
  obtain ⟨u,hu⟩ := exists_componentwise_constant_trace hb a
  let β := a - ddC 1 X u
  have hβ : classOf 1 X β = c :=
    ((class_eq_iff 1 X a β).mpr ⟨u,(sub_add_cancel a (ddC 1 X u)).symm⟩).symm.trans ha
  have hn : IsNef 1 X (classOf 1 X β) := hβ.symm ▸ hc
  have hs := metricTrace_nonneg_of_kahler_ray hb (kahler_ray_of_nef hb hn) hu
  refine ⟨β,hβ,?_⟩
  intro e z hz v
  by_cases hv : v = 0
  · subst v
    rw [ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) (by rfl)]
  let r := metricTrace hb β (e.val.symm z)
  have ht := metricTrace_apply hb β e hz
  have hm : (metricMatrix b e z)⁻¹ * metricMatrix β e z = r • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    rw [show i = 0 from Subsingleton.elim _ _,show j = 0 from Subsingleton.elim _ _]
    simpa [Matrix.trace,Fin.sum_univ_one,Complex.real_smul,r] using ht.symm
  have he : metricMatrix β e z = metricMatrix (r • b) e z := by
    have hh := congrArg (fun B ↦ metricMatrix b e z * B) hm
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (metricMatrix_posDef hb e hz).det_pos.ne'),Matrix.one_mul,
      Matrix.mul_smul,Matrix.mul_one] at hh
    rw [metricMatrix_smul]
    exact hh
  rw [metricMatrix_eval β e hz,he,← metricMatrix_eval (r • b) e hz]
  exact mul_nonneg (hs _) (hb e z hz v hv).le

theorem curve_potential_bounds :
    (∀ (p : ↥(closedForms 1 X)) (hp : IsKahler p) (τ : ℝ), 0 < τ →
      ScalarPotentialLower p hp τ) ∧
    (∀ (p : ↥(closedForms 1 X)), IsKahler p → ∀ α : ↥(closedForms 1 X),
      IsNef 1 X (classOf 1 X α) → HasBoundedPotential p α) :=
  potential_bounds_of_semipositive_nef curve_semipositive_of_nef

end Curves

namespace SphereProduct
local notation "S" => (OnePoint ℂ × OnePoint ℂ)

theorem product_semipositive_of_nef (c : H11 2 S) (hc : IsNef 2 S c) :
    HasSemipositiveRepresentative 2 S c := by
  let L : (ℝ × ℝ) →ₗ[ℝ] ↥(closedForms 2 S) :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight (fsPull 0) + (LinearMap.snd ℝ ℝ ℝ).smulRight (fsPull 1)
  apply semipositive_of_linear_section (L.comp productBasis.symm.toLinearMap) _ _ hc
  · intro p
    obtain ⟨⟨r,s⟩,rfl⟩ := productBasis.surjective p
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,productBasis_apply]
    change classOf 2 S (r • fsPull 0 + s • fsPull 1) = _
    rw [map_add,map_smul,map_smul]
  intro p hp
  obtain ⟨⟨r,s⟩,rfl⟩ := productBasis.surjective p
  rw [productBasis_apply,product_cone_iff] at hp
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  exact product_kahler hp.1 hp.2

theorem product_potential_bounds :
    (∀ (p : ↥(closedForms 2 S)) (hp : IsKahler p) (τ : ℝ), 0 < τ →
      ScalarPotentialLower p hp τ) ∧
    (∀ (p : ↥(closedForms 2 S)), IsKahler p → ∀ α : ↥(closedForms 2 S),
      IsNef 2 S (classOf 2 S α) → HasBoundedPotential p α) :=
  potential_bounds_of_semipositive_nef product_semipositive_of_nef

end SphereProduct

namespace Ruled

theorem blowup_semipositive_of_nef (c : H11 2 Surface) (hc : IsNef 2 Surface c) :
    HasSemipositiveRepresentative 2 Surface c := by
  let L : (ℝ × ℝ) →ₗ[ℝ] ↥(closedForms 2 Surface) := {
    toFun := fun p ↦ representative p.1 p.2
    map_add' := by
      intro p q
      simp only [Prod.fst_add,Prod.snd_add,representative,div_eq_mul_inv]
      module
    map_smul' := by
      intro r p
      simp only [Prod.smul_fst,Prod.smul_snd,representative,div_eq_mul_inv,RingHom.id_apply,
        smul_eq_mul]
      module }
  apply semipositive_of_linear_section (L.comp basis.symm.toLinearMap) _ _ hc
  · intro p
    obtain ⟨⟨x,y⟩,rfl⟩ := basis.surjective p
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,basis_apply]
    exact representative_class x y
  intro p hp
  obtain ⟨⟨x,y⟩,rfl⟩ := basis.surjective p
  rw [basis_apply,cone] at hp
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  exact representative_kahler hp

theorem blowup_potential_bounds :
    (∀ (p : ↥(closedForms 2 Surface)) (hp : IsKahler p) (τ : ℝ), 0 < τ →
      ScalarPotentialLower p hp τ) ∧
    (∀ (p : ↥(closedForms 2 Surface)), IsKahler p → ∀ α : ↥(closedForms 2 Surface),
      IsNef 2 Surface (classOf 2 Surface α) → HasBoundedPotential p α) :=
  potential_bounds_of_semipositive_nef blowup_semipositive_of_nef

end Ruled
end KAWA
