module

public import LeanGeometry.KahlerRicciFlow.TerminalMetric
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Abel

/-! # Smooth convergence of the metric up to the terminal time in KAWA §3.4 -/

public section
namespace KAWA
open Filter Set
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b χ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

private theorem norm_iteratedFDeriv_hessian (g : V → ℝ) (m : ℕ) (z : V) :
    ‖iteratedFDeriv ℝ m (iteratedFDeriv ℝ 2 g) z‖ =
      ‖iteratedFDeriv ℝ (m + 2) g z‖ := by
  rw [iteratedFDeriv_succ_eq_comp_left (n := 1),
    LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_fderiv,
    iteratedFDeriv_succ_eq_comp_left (n := 0),
    LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_fderiv,
    iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]

omit [CompactSpace X] [T2Space X] in
private theorem norm_iteratedFDeriv_ddC_le (g : FunR) (e : Chart n X) (m : ℕ)
    {z : V} (hz : z ∈ e.val.target) :
    ‖iteratedFDeriv ℝ m ((ddC n X g).val e) z‖ ≤
      ‖ddCOfHessian n‖ * ‖iteratedFDeriv ℝ (m + 2) (g ∘ e.val.symm) z‖ := by
  have he : (ddC n X g).val e =ᶠ[𝓝 z]
      ddCOfHessian n ∘ iteratedFDeriv ℝ 2 (g ∘ e.val.symm) := by
    filter_upwards [e.val.open_target.mem_nhds hz] with y hy
    exact (ddC_apply g e hy).trans
      (extDeriv_dC_eq_ddCOfHessian ((smooth_in_chart g e hy).of_le (by simp)))
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds, ← norm_iteratedFDeriv_hessian]
  exact (ddCOfHessian n).norm_iteratedFDeriv_comp_left
    ((smooth_in_chart g e hz).iteratedFDeriv_right (m := m) (by simp)) le_rfl

omit [CompactSpace X] [T2Space X] in
private theorem dist_form_jet_le (b χ : ↥(closedForms n X)) (T t : ℝ) (f g : FunR)
    (e : Chart n X) (m : ℕ) {z : V} (hz : z ∈ e.val.target) :
    dist (iteratedFDeriv ℝ m ((b + T • χ + ddC n X f).val e) z)
        (iteratedFDeriv ℝ m ((b + t • χ + ddC n X g).val e) z) ≤
      ‖T - t‖ * ‖iteratedFDeriv ℝ m (χ.val e) z‖ + ‖ddCOfHessian n‖ *
        dist (iteratedFDeriv ℝ (m + 2) (f ∘ e.val.symm) z)
          (iteratedFDeriv ℝ (m + 2) (g ∘ e.val.symm) z) := by
  have h (a : ↥(closedForms n X)) : ContDiffAt ℝ m (a.val e) z :=
    (a.property.2.1 e z hz).1.of_le (by simp)
  have hs (a : FunR) : ContDiffAt ℝ (m + 2 : ℕ) (a ∘ e.val.symm) z :=
    (smooth_in_chart a e hz).of_le (by simp)
  have he : b + T • χ + ddC n X f - (b + t • χ + ddC n X g) =
      (T - t) • χ + ddC n X (f - g) := by
    rw [sub_smul, map_sub]
    abel
  rw [dist_eq_norm_sub, dist_eq_norm_sub,
    ← iteratedFDeriv_sub_apply (h _) (h _), ← iteratedFDeriv_sub_apply (hs _) (hs _)]
  change ‖iteratedFDeriv ℝ m
    ((b + T • χ + ddC n X f - (b + t • χ + ddC n X g)).val e) z‖ ≤ _
  rw [he]
  change ‖iteratedFDeriv ℝ m (((T - t) • χ).val e + (ddC n X (f - g)).val e) z‖ ≤ _
  rw [iteratedFDeriv_add_apply (h _) (h _)]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ (norm_iteratedFDeriv_ddC_le (f - g) e m hz)
  change ‖iteratedFDeriv ℝ m ((T - t) • χ.val e) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (h χ), norm_smul]

/-- Uniform convergence of every local spatial derivative of the two-forms
follows from the potential estimate two real derivatives higher. -/
theorem terminal_form_jet_limit (hw : IsKahlerRicciFlow b w T) (hT : 0 < T)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) (f : FunR)
    (hjet : ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m
        (flowPotential hw.1 hw.2.2.choose Ω t ∘ e.val.symm))
        (iteratedFDeriv ℝ m (f ∘ e.val.symm)) (𝓝[<] T) K)
    (e : Chart n X) (m : ℕ) (K : Set V) (hK : IsCompact K) (hs : K ⊆ e.val.target) :
    TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m ((w t).val e))
      (iteratedFDeriv ℝ m ((b + T • χ + ddC n X f).val e)) (𝓝[<] T) K := by
  have hc : ContinuousOn (iteratedFDeriv ℝ m (χ.val e)) K :=
    fun z hz ↦ ((χ.property.2.1 e z (hs hz)).1.continuousAt_iteratedFDeriv
      (by simp)).continuousWithinAt
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc
  have hd := hjet e (m + 2) K hK hs
  rw [tendstoUniformlyOn_iff_tendsto, tendsto_uniformity_iff_dist_tendsto_zero] at hd ⊢
  have ht : Tendsto Prod.fst ((𝓝[<] T) ×ˢ principal K) (𝓝 T) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hu := (((tendsto_const_nhds (x := T)).sub ht).norm.mul_const B).add
    (hd.const_mul ‖ddCOfHessian n‖)
  simp only [sub_self, norm_zero, zero_mul, mul_zero, add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
  rw [eventually_prod_principal_iff]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)] with t ht ht₀
  intro z hz
  rw [hw.potential_form Ω hχ (t := t) ⟨le_of_lt ht₀,ht⟩]
  exact (dist_form_jet_le b χ T t f (flowPotential hw.1 hw.2.2.choose Ω t) e m (hs hz)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hB z hz) (norm_nonneg _)) le_rfl)

local notation "Alt" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private noncomputable def metricCoefficientMap (e : Chart n X) : Alt →L[ℝ] Mat where
  toFun a := formMatrix (fun _ _ ↦ a) e 0
  map_add' a b := formMatrix_add (fun _ _ ↦ a) (fun _ _ ↦ b) e 0
  map_smul' c a := formMatrix_smul c (fun _ _ ↦ a) e 0
  cont := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have he (v : V) : Continuous (fun a : Alt ↦ (a ![Pi.single i 1,v] / 2 : ℝ)) :=
      (ContinuousAlternatingMap.apply ℝ V ℝ ![Pi.single i 1,v]).continuous.div_const 2
    exact (Complex.continuous_ofReal.comp (he (Complex.I • Pi.single j 1))).add
      ((Complex.continuous_ofReal.comp (he (Pi.single j 1))).mul continuous_const)

/-- Smooth convergence in the matrix convention used for Ricci curvature
and the scalar equation. This uses the same chart, order and compact set
as convergence of the real alternating forms. -/
theorem terminal_metricMatrix_jet_limit (hw : IsKahlerRicciFlow b w T) (hT : 0 < T)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) (f : FunR)
    (hjet : ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m
        (flowPotential hw.1 hw.2.2.choose Ω t ∘ e.val.symm))
        (iteratedFDeriv ℝ m (f ∘ e.val.symm)) (𝓝[<] T) K)
    (e : Chart n X) (m : ℕ) (K : Set V) (hK : IsCompact K) (hs : K ⊆ e.val.target) :
    TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m (metricMatrix (w t) e))
      (iteratedFDeriv ℝ m (metricMatrix (b + T • χ + ddC n X f) e)) (𝓝[<] T) K := by
  let L := metricCoefficientMap e
  let A := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m ↦ V) Alt Mat L
  let a := b + T • χ + ddC n X f
  have h := terminal_form_jet_limit hw hT Ω hχ f hjet e m K hK hs
  have hA : TendstoUniformlyOn (fun t ↦ A ∘ iteratedFDeriv ℝ m ((w t).val e))
      (A ∘ iteratedFDeriv ℝ m (a.val e)) (𝓝[<] T) K := by
    intro u hu
    exact h _ (A.uniformContinuous hu)
  have he (c : ↥(closedForms n X)) :
      EqOn (A ∘ iteratedFDeriv ℝ m (c.val e)) (iteratedFDeriv ℝ m (metricMatrix c e)) K := by
    intro z hz
    exact (L.iteratedFDeriv_comp_left (c.property.2.1 e z (hs hz)).1 (i := m) (by simp)).symm
  exact (hA.congr_right (he a)).congr (Eventually.of_forall fun t ↦ he (w t))

end KAWA
