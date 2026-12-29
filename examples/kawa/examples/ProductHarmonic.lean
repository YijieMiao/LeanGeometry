module

public import ProductRatio
public import ProductSwap
import Mathlib.Tactic.FieldSimp

/-! # Harmonicity of the first ratio and the product cohomology calculation -/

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


theorem firstRatio_harmonic (a : ↥(closedForms 2 S)) (c : ℝ)
    (hc : ∀ x, metricTrace prod_kahler a x = c) :
    complexLaplacian prod_kahler (firstRatio a) = 0 := by
  ext x
  let e := achart V x
  let z := e.val x
  have hz : z ∈ e.val.target := e.val.map_source (mem_chart_source _ _)
  let f := firstRatio a ∘ e.val.symm
  have hf : ContDiffAt ℝ 2 f z := (smooth_in_chart _ e hz).of_le (by simp)
  have hd (i : Fin 2) : ContDiffAt ℝ 2 (fun y ↦ (metricMatrix a e y i i).re) z :=
    Complex.reCLM.contDiff.contDiffAt.comp z ((metricMatrix_entry_smooth a e hz i i).of_le (by simp))
  have h₁ := levi_along 1 z (d(z,0)) 0 (hd 0) hf (by
    intro t
    rw [(diag_ratios a c hc e _).1,Complex.ofReal_re]
    simp [f,Pi.single_eq_of_ne])
  have h₂ := levi_along 0 z (-(d(z,1))) (d(z,1) * c) (hd 1) hf (by
    intro t
    rw [(diag_ratios a c hc e _).2,Complex.ofReal_re]
    simp [f,Pi.single_eq_of_ne]
    ring)
  have h := swap_diagonal_levi a e hz
  rw [h₁,h₂,Complex.ofReal_neg] at h
  have h₀ : Complex.ofReal (d(z,0)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h₃ : Complex.ofReal (d(z,1)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have he := complexLaplacian_apply prod_kahler (firstRatio a) e hz
  have hx : e.val.symm z = x := e.val.left_inv (mem_chart_source _ _)
  rw [prod_trace,hx] at he
  apply Complex.ofReal_injective
  rw [he]
  change _ = ((0 : ℝ) : ℂ)
  rw [Complex.ofReal_zero]
  rw [div_add_div _ _ h₀ h₃,div_eq_zero_iff]
  left
  unfold f at h
  linear_combination h

theorem firstRatio_constant (a : ↥(closedForms 2 S)) (c : ℝ)
    (hc : ∀ x, metricTrace prod_kahler a x = c) :
    ∃ r : ℝ, ∀ x, firstRatio a x = r := by
  have h := (exact_poisson_iff_ddC prod_kahler IsExactForm.zero (firstRatio a)).mp
    ((firstRatio_harmonic a c hc).trans (map_zero _).symm)
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨r,hr⟩ := constant_on_component_of_ddC_zero _ h x
  rw [PreconnectedSpace.connectedComponent_eq_univ] at hr
  exact ⟨r,fun y ↦ hr y (mem_univ _)⟩

end KAWA.SphereProduct
