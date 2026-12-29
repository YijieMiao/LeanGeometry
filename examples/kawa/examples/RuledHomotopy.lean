module

public import RuledContraction
import Mathlib.Tactic.Linarith

/-! # Integrating the contraction along an affine linear homotopy -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 360000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


open ContinuousAlternatingMap MeasureTheory
local notation "Λ₂" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "EndR" => (V →L[ℝ] V)
local notation "Cov" => (V →L[ℝ] ℝ)

@[expose] def homotopy (w : V → Λ₂) (M N : EndR) (z : V) : Cov :=
  ∫ t in Ioc (0 : ℝ) 1, kernel w M N z t

theorem homotopy_smooth {w : V → Λ₂} (hw : ContDiff ℝ ∞ w) (M N : EndR) :
    ContDiff ℝ ∞ (homotopy w M N) :=
  ContDiff.parametric_integral (f := kernel w M N) (n := ⊤) isCompact_Icc Ioc_subset_Icc_self
    measure_Ioc_lt_top.ne (kernel_smooth hw M N)

theorem kernel_continuous {w : V → Λ₂} (hw : ContDiff ℝ ∞ w) (M N : EndR) (z : V) :
    Continuous (kernel w M N z) :=
  (kernel_smooth hw M N).continuous.comp (f := fun t : ℝ ↦ (z,t))
    ((continuous_const (y := z)).prodMk continuous_id)

theorem homotopy_eval {w : V → Λ₂} (hw : ContDiff ℝ ∞ w) (M N : EndR) (z u : V) :
    homotopy w M N z u = ∫ t in Ioc (0 : ℝ) 1, kernel w M N z t u :=
  ContinuousLinearMap.integral_apply ((kernel_continuous hw M N z).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self) _

private theorem fundamental (g : V → ℝ → Cov) (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (z u v : V) (p : ℝ → ℝ) (hp : ∀ t, HasDerivAt p
      (fderiv ℝ (fun x ↦ g x t) z u v - fderiv ℝ (fun x ↦ g x t) z v u) t) :
    let B := fun x ↦ ∫ t in Ioc (0 : ℝ) 1, g x t
    fderiv ℝ B z u v - fderiv ℝ B z v u = p 1 - p 0 := by
  dsimp only
  let d := fun t : ℝ ↦ fderiv ℝ (fun x ↦ g x t) z
  have h : HasFDerivAt (fun x ↦ ∫ t in Ioc (0 : ℝ) 1, g x t) (∫ t in Ioc (0 : ℝ) 1, d t) z :=
    hasFDerivAt_integral_of_contDiffOn (f := g) univ_mem isCompact_Icc
      measure_Ioc_lt_top.ne Ioc_subset_Icc_self (hg.of_le (by simp)).contDiffOn
  have hs : ContDiff ℝ ∞ (Function.uncurry (fun (t : ℝ) (x : V) ↦ g x t)) :=
    hg.comp (f := fun p : ℝ × V ↦ (p.2,p.1)) (contDiff_snd.prodMk contDiff_fst)
  have hd : Continuous d := (hs.fderiv (f := fun (t : ℝ) (x : V) ↦ g x t) (g := fun _ ↦ z) (n := ∞) contDiff_const (by simp)).continuous
  have hi : IntegrableOn d (Ioc (0 : ℝ) 1) :=
    hd.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hd' (x : V) : Continuous (fun t ↦ d t x) := hd.clm_apply continuous_const
  have hi' (x : V) : IntegrableOn (fun t ↦ d t x) (Ioc (0 : ℝ) 1) :=
    (hd' x).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hd'' (x y : V) : Continuous (fun t ↦ d t x y) := (hd' x).clm_apply continuous_const
  have hi'' (x y : V) : IntegrableOn (fun t ↦ d t x y) (Ioc (0 : ℝ) 1) :=
    (hd'' x y).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [h.fderiv,ContinuousLinearMap.integral_apply hi u,ContinuousLinearMap.integral_apply hi v,
    ContinuousLinearMap.integral_apply (hi' u),ContinuousLinearMap.integral_apply (hi' v),
    ← integral_sub (hi'' u v) (hi'' v u),← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := p)
    (f' := fun t ↦ d t u v - d t v u) (fun t _ ↦ hp t)
    (((hd'' u v).sub (hd'' v u)).intervalIntegrable 0 1)

theorem homotopy_d {w : V → Λ₂} (hw : ContDiff ℝ ∞ w) (hc : ∀ z, extDeriv w z = 0)
    (M N : EndR) (z u v : V) :
    fderiv ℝ (homotopy w M N) z u v - fderiv ℝ (homotopy w M N) z v u =
      w ((M+N) z) ![(M+N) u,(M+N) v] - w (M z) ![M u,M v] := by
  have he := fundamental _ (kernel_smooth hw M N) z u v
    (fun t ↦ dualPair (w (segment M N t z)) (segment M N t u) (segment M N t v))
    (homotopy_deriv hw hc M N z u v)
  simp only [dualPair_apply,segment,one_smul,zero_smul,add_zero] at he
  exact he

end KAWA.Ruled
