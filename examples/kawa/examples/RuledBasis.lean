module

public import RuledBundle
public import RuledGlue
public import RuledOverlap
public import RuledIntersection
public import LeanGeometry.Geometry.Kahler.Potential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! # Computation of the full real (1,1) cohomology of the one-point blowup

Vanishing periods give a primitive on each line bundle by the relative
homotopy formula. The difference on the punctured plane has a primitive,
so a smooth cutoff produces a single global primitive. The compact Kähler
dd-bar lemma identifies the resulting form with zero in the quotient.
-/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


local notation "P" => OnePoint ℂ

theorem section_exact (w : ↥(closedForms 2 Surface))
    (hw : ∀ j, classOf 1 P (restrictForm j w) = 0) : IsExactForm w := by
  choose γ hs hd hc using fun j ↦ bundle_primitive w j (hw j)
  let β := fun i j ↦ γ j i
  obtain ⟨F,hF,hdF⟩ := overlap_primitive w β (fun i j ↦ hs j i)
    (fun i j ↦ hd j i) (fun i j ↦ hc j i)
  exact glue_primitive w β (fun i j ↦ hs j i) (fun i j ↦ hd j i) (fun i j ↦ hc j i) F hF hdF

theorem period_injective {p q : ↥(closedForms 2 Surface)}
    (h : ∀ j, period j p = period j q) :
    classOf 2 Surface p = classOf 2 Surface q := by
  have hz (j : Bool) : classOf 1 P (restrictForm j (p-q)) = 0 := by
    obtain ⟨r,hr⟩ := curve_class Sphere.fubiniStudy_kahler (restrictForm j p)
    obtain ⟨s,hs⟩ := curve_class Sphere.fubiniStudy_kahler (restrictForm j q)
    rw [← map_smul] at hr hs
    have he := h j
    rw [period,period,topPowerIntegral_eq_of_class_eq Sphere.fubiniStudy_kahler hr,
      topPowerIntegral_eq_of_class_eq Sphere.fubiniStudy_kahler hs,topPowerIntegral_smul,
      topPowerIntegral_smul,pow_one,pow_one,Sphere.fubiniStudy_top_integral] at he
    have hrs := mul_right_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) he
    rw [map_sub,map_sub,hr,hs,hrs,sub_self]
  obtain ⟨u,hu⟩ := exists_exact_potential (weighted_kahler zero_lt_one zero_lt_one)
    (section_exact (p-q) hz)
  rw [class_eq_iff]
  exact ⟨u,by rw [hu,add_sub_cancel]⟩

theorem class_periods (p : ↥(closedForms 2 Surface)) :
    classOf 2 Surface p = period true p • a + (-period false p) • b := by
  rw [← representative_class]
  apply period_injective
  intro j
  obtain ⟨he,hh⟩ := periods (representative_class (period true p) (-period false p))
  cases j
  · rw [he,neg_neg]
  exact hh.symm

theorem coordinates (α : H11 2 Surface) :
    ∃! r : ℝ × ℝ, α = r.1 • a + r.2 • b := by
  obtain ⟨p,rfl⟩ := (ddC 2 Surface).range.mkQ_surjective α
  refine ⟨(period true p,-period false p),class_periods p,?_⟩
  intro r h
  obtain ⟨h₁,h₂⟩ := coordinates_unique (p := p) h (class_periods p)
  exact Prod.ext h₁ h₂

@[expose] def basis : (ℝ × ℝ) ≃ₗ[ℝ] H11 2 Surface :=
  LinearEquiv.ofBijective
    { toFun := fun r ↦ r.1 • a + r.2 • b
      map_add' := by
        intro p q
        simp only [Prod.fst_add,Prod.snd_add,add_smul]
        abel
      map_smul' := by
        intro c p
        simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_add,smul_smul,
          RingHom.id_apply] }
    ⟨fun p q h ↦ (coordinates (p.1 • a + p.2 • b)).unique (y₁ := p) (y₂ := q) rfl h,
      fun x ↦ by
        obtain ⟨r,h,_⟩ := coordinates x
        exact ⟨r,h.symm⟩⟩

theorem basis_apply (x y : ℝ) : basis (x,y) = x • a + y • b := rfl

end KAWA.Ruled
