module

public import ProductHarmonic
public import ProductCross
public import ProductCone
import Mathlib.Tactic.FinCases

/-! # A basis of H¹˒¹ on the product of two projective lines

Take a constant-trace representative using the scalar Poisson equation.
Harmonicity fixes the ratio in the first direction, hence the second one too.
The off-diagonal remainder vanishes by holomorphicity and inversion at infinity.
-/

public section
noncomputable section
namespace KAWA.SphereProduct
open Set Filter
open scoped ContDiff Manifold Topology
local notation "P" => OnePoint ℂ
local notation "S" => (OnePoint ℂ × OnePoint ℂ)
local notation "V" => (Fin 2 → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), S; 𝓘(ℝ, ℝ), ℝ⟯
local notation "d(" z "," i ")" => (1 + ‖z i‖ ^ 2)⁻¹ ^ 2
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

local notation "A₀" => classOf 2 S (fsPull 0)
local notation "A₁" => classOf 2 S (fsPull 1)

theorem product_constant_trace (a : ↥(closedForms 2 S)) (c : ℝ)
    (hc : ∀ x, metricTrace prod_kahler a x = c) :
    ∃ r : ℝ, a = r • fsPull 0 + (c-r) • fsPull 1 := by
  obtain ⟨r,hr⟩ := firstRatio_constant a c hc
  refine ⟨r,sub_eq_zero.mp (zero_of_diag _ ?_)⟩
  intro e z i
  obtain ⟨h₀,h₁⟩ := diag_ratios a c hc e z
  rw [hr,mul_comm] at h₀ h₁
  rw [sub_eq_add_neg,← neg_one_smul ℝ (_ + _),metricMatrix_add,metricMatrix_smul,
    product_metricMatrix]
  fin_cases i <;>
    simp [h₀,h₁]

theorem product_coordinates (x : H11 2 S) :
    ∃! p : ℝ × ℝ, x = p.1 • A₀ + p.2 • A₁ := by
  obtain ⟨a,rfl⟩ := (ddC 2 S).range.mkQ_surjective x
  obtain ⟨u,hu⟩ := exists_componentwise_constant_trace prod_kahler a
  obtain ⟨c,hc⟩ := hu (default : S)
  rw [PreconnectedSpace.connectedComponent_eq_univ] at hc
  obtain ⟨r,he⟩ := product_constant_trace (a - ddC 2 S u) c (fun y ↦ hc y (mem_univ _))
  have h : classOf 2 S a = r • A₀ + (c-r) • A₁ := by
    rw [← map_smul,← map_smul,← map_add,class_eq_iff]
    exact ⟨u,sub_eq_iff_eq_add.mp he⟩
  exact ⟨(r,c-r),h,fun _ hq ↦ product_class_injective (hq.symm.trans h)⟩

/-- The linear identification, oriented from the coefficients to the classes. -/
@[expose] def productBasis : (ℝ × ℝ) ≃ₗ[ℝ] H11 2 S :=
  LinearEquiv.ofBijective
    { toFun := fun p ↦ p.1 • A₀ + p.2 • A₁
      map_add' := by
        intro p q
        simp only [Prod.fst_add,Prod.snd_add,add_smul]
        abel
      map_smul' := by
        intro c p
        simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_add,smul_smul,
          RingHom.id_apply] }
    ⟨product_class_injective,fun x ↦ by
      obtain ⟨p,h,_⟩ := product_coordinates x
      exact ⟨p,h.symm⟩⟩

theorem productBasis_apply (r s : ℝ) : productBasis (r,s) = r • A₀ + s • A₁ := rfl

end KAWA.SphereProduct
