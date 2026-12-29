module

public import RuledCov
import Mathlib.Tactic.Linarith

/-! # Integrating the contraction along an affine linear homotopy -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


open ContinuousAlternatingMap MeasureTheory
local notation "Λ₂" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "EndR" => (V →L[ℝ] V)
local notation "Cov" => (V →L[ℝ] ℝ)

@[expose] def segment (M N : EndR) (t : ℝ) : EndR := M + t • N

@[expose] def kernel (w : V → Λ₂) (M N : EndR) (z : V) (t : ℝ) : Cov :=
  (dualPair (w (segment M N t z)) (N z)).comp (segment M N t)

theorem kernel_smooth {w : V → Λ₂} (hw : ContDiff ℝ ∞ w) (M N : EndR) :
    ContDiff ℝ ∞ (Function.uncurry (kernel w M N)) := by
  have hs : ContDiff ℝ ∞ (fun p : V × ℝ ↦ segment M N p.2) :=
    contDiff_const.add (contDiff_snd.smul contDiff_const)
  exact ((dualPair.contDiff.comp (hw.comp (hs.clm_apply contDiff_fst))).clm_apply
    (N.contDiff.comp contDiff_fst)).clm_comp hs

theorem kernel_deriv {w : V → Λ₂} (hw : ContDiff ℝ ∞ w) (M N : EndR) (z u v : V) (t : ℝ) :
    fderiv ℝ (fun x ↦ kernel w M N x t) z u v =
      dualPair (w (segment M N t z)) (N u) (segment M N t v) +
      dualPair (fderiv ℝ w (segment M N t z) (segment M N t u)) (N z) (segment M N t v) := by
  let P := segment M N t
  have hd := dualPair.hasFDerivAt.comp z
    (((hw.differentiable (by simp) (P z)).hasFDerivAt).comp z P.hasFDerivAt)
  have hh := (hd.clm_apply (N.hasFDerivAt (x := z))).clm_comp (hasFDerivAt_const P z)
  unfold kernel
  erw [hh.fderiv]
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,
    _root_.zero_apply,_root_.map_zero,zero_add,ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply,Function.comp_apply]
  rfl

private theorem line_deriv (M N : EndR) (z : V) (t : ℝ) :
    HasDerivAt (fun s ↦ segment M N s z) (N z) t := by
  simpa only [segment,_root_.add_apply,_root_.smul_apply,
    one_smul,id_eq] using (((hasDerivAt_id' t).smul_const (N z)).const_add (M z))

theorem homotopy_deriv {w : V → Λ₂} (hw : ContDiff ℝ ∞ w) (hc : ∀ z, extDeriv w z = 0)
    (M N : EndR) (z u v : V) (t : ℝ) :
    HasDerivAt (fun s ↦ dualPair (w (segment M N s z)) (segment M N s u) (segment M N s v))
      (fderiv ℝ (fun x ↦ kernel w M N x t) z u v -
        fderiv ℝ (fun x ↦ kernel w M N x t) z v u) t := by
  let P := segment M N t
  have hd := dualPair.hasFDerivAt.comp_hasDerivAt t
    (((hw.differentiable (by simp) (P z)).hasFDerivAt).comp_hasDerivAt t (line_deriv M N z t))
  have ht := (hd.clm_apply (line_deriv M N u t)).clm_apply (line_deriv M N v t)
  rw [kernel_deriv hw,kernel_deriv hw]
  simp only [_root_.add_apply,Function.comp_apply] at ht
  rw [pair_swap _ (N v) (segment M N t u)]
  have h := pair_closed (hc (P z)) (N z) (P u) (P v)
  convert ht using 1
  dsimp only [P] at *
  linarith

end KAWA.Ruled
