module

public import CTUpperTest
public import CTRegularTransitionDescent
public import LeanGeometry.Geometry.Kahler.Nef
public import LeanGeometry.Geometry.Kahler.Pluriharmonic
import Mathlib.Tactic.Linarith
public import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Module
public import LeanGeometry.Analysis.PDE.SingularNormalization

/-! # Nef perturbations and the strict exterior branch in CT, p. 17 -/

public section
noncomputable section
namespace KAWA.CT
open Set Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ} {a : H11 n X}
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open scoped MatrixOrder ComplexOrder
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

variable {u : X → WithBot ℝ} {γ ν : ℝ} {x : X}

theorem nef_positive (hb : IsKahler b) (hn : IsNef n X (classOf n X p)) (hγ : 0 < γ) :
    ∃ ρ : FunR, (∀ y, 0 < ρ y) ∧ IsKahler (p + ddC n X ρ + γ • b) := by
  obtain ⟨φ,hφ⟩ := (nef_iff n X b p hb).mp hn γ hγ
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn φ.contMDiff.continuous.continuousOn
  let C : FunR := ContMDiffMap.const (B+1)
  have hC : ddC n X C = 0 := ddC_zero_of_locally_constant _ (fun _ ↦ .of_forall fun _ ↦ rfl)
  refine ⟨φ+C,?_,by rwa [map_add,hC,add_zero]⟩
  intro y
  change 0 < φ y + (B + 1)
  linarith [neg_le_abs (φ y),Real.norm_eq_abs (φ y),hB y (mem_univ _)]

theorem scaledBranch_le_iff (hν : 0 < ν) (a : WithBot ℝ) (d r : ℝ) :
    scaledBranch ν d a ≤ ↑r ↔ a ≤ ↑(ν⁻¹ * (r - (1-ν)*d)) := by
  rcases eq_or_ne a ⊥ with h|h
  · simp [h,scaledBranch]
  obtain ⟨t,rfl⟩ := WithBot.ne_bot_iff_exists.mp h
  rw [scaledBranch,WithBot.map_coe,← WithBot.coe_add,WithBot.coe_le_coe,WithBot.coe_le_coe,
    le_inv_mul_iff₀ hν,le_sub_iff_add_le]

theorem UpperLeviAt.mix (h : UpperLeviAt b p γ u x)
    (hν : 0 < ν) (h1 : ν < 1) {ρ : FunR}
    (hρ : IsKahler (p + ddC n X ρ + (ν * γ) • b)) :
    UpperLeviAt b p (ν^2*γ) (fun y ↦ scaledBranch ν (ρ y) (u y)) x := by
  intro f he hloc e z hz hx
  change scaledBranch ν (ρ x) (u x) = ↑(f x) at he
  let g : FunR := ν⁻¹ • (f - (1-ν) • ρ)
  have he' : u x = ↑(g x) := by
    rcases eq_or_ne (u x) ⊥ with hu|hu
    · simp [hu,scaledBranch] at he
    obtain ⟨t,ht⟩ := WithBot.ne_bot_iff_exists.mp hu
    rw [← ht,scaledBranch,WithBot.map_coe,← WithBot.coe_add,WithBot.coe_eq_coe] at he
    change u x = ↑(ν⁻¹ * (f x - (1-ν)*ρ x))
    rw [← ht,← he,add_sub_cancel_right,inv_mul_cancel_left₀ hν.ne']
  have hl : ∀ᶠ y in 𝓝 x, u y ≤ ↑(g y) :=
    hloc.mono fun y hy ↦ (scaledBranch_le_iff hν _ _ _).mp hy
  let A := p + ddC n X g
  let D := p + ddC n X ρ + (ν*γ) • b
  have hi := smul_le_smul_of_nonneg_left (h g he' hl e z hz hx) hν.le
  have hk := (metricMatrix_posDef (hρ.smul (sub_pos.mpr h1)) e hz).posSemidef.nonneg
  have hf : ν • g = f - (1-ν) • ρ := smul_inv_smul₀ hν.ne' _
  have hh : ν • A + (1-ν) • D = (p + ddC n X f) + ((1-ν)*(ν*γ)) • b := by
    unfold A D
    rw [smul_add,← map_smul,hf,map_sub,map_smul]
    module
  have hl' := add_le_add hi hk
  rw [add_zero,← metricMatrix_smul ν (p + ddC n X g),← metricMatrix_add,hh,metricMatrix_add _ (_ • b),
    metricMatrix_smul,smul_smul] at hl'
  conv_lhs at hl' => rw [show ν * γ = ν^2 * γ + (1-ν)*(ν*γ) by ring,add_smul]
  exact le_of_add_le_add_right hl'

theorem nef_exterior (hb : IsKahler b) (hn : IsNef n X (classOf n X p))
    (hγ : 0 < γ) (h : ∀ x, UpperLeviAt b p γ u x) (hν : 0 < ν) (h1 : ν < 1) :
    ∃ ρ : FunR, (∀ y, 0 < ρ y) ∧
      ∀ x, UpperLeviAt b p (ν^2*γ) (fun y ↦ scaledBranch ν (ρ y) (u y)) x := by
  obtain ⟨ρ,hpos,hρ⟩ := nef_positive hb hn (mul_pos hν hγ)
  exact ⟨ρ,hpos,fun x ↦ (h x).mix hν h1 hρ⟩

end KAWA.CT
