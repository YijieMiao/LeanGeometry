module

public import EHigher

/-! # A constant translated integral has zero first variation -/

public section
noncomputable section
namespace KAWA.Elliptic
open Set Filter MeasureTheory DifferentialGeometry.Analysis.Schauder
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 5

variable {n l : ℕ} {α ε lam : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "W" => EuclideanSpace ℝ (Fin l)
local notation "P" => (E →L[ℝ] W)
variable {U : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
  {Ψ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin l)) → ℝ}

open ContinuousLinearMap

/-- Differentiate a translated test integral on its fixed compact support.
Only the first factor moves. -/
theorem derivative_of_constant_pairing (ho : IsOpen U) (A : E → P →L[ℝ] ℝ)
    (hA : ContDiffOn ℝ 1 A U) (B : E → P) (hB : Continuous B)
    {K : Set E} (hc : IsCompact K) (hs : K ⊆ U)
    (hsupp : ∀ x ∉ K, B x = 0)
    {c : ℝ} (h : ∀ᶠ v : E in 𝓝 0, (∀ x ∈ K, v+x ∈ U) ∧
      (∫ x in K, A (v+x) (B x)) = c) (d : E) :
    (∫ x in U, fderiv ℝ A x d (B x)) = 0 := by
  let S := {v : E | ∀ x ∈ K, v+x ∈ U}
  have hS : S ∈ 𝓝 (0:E) := h.mono fun _ hv ↦ hv.1
  let F := fun v x ↦ A (v+x) (B x)
  let D := fun v x ↦ (fderiv ℝ A (v+x)).flip (B x)
  have hm : MapsTo (fun p : E × E ↦ p.1+p.2) (S ×ˢ K) U :=
    fun _ hp ↦ hp.1 _ hp.2
  have hd (x : E) (hx : x ∈ K) (v : E) (hv : v ∈ S) :
      HasFDerivAt (fun y ↦ F y x) (D v x) v := by
    have hdA := ((hA.contDiffAt (ho.mem_nhds (hv x hx))).differentiableAt one_ne_zero).hasFDerivAt
    have hi := hdA.comp v ((hasFDerivAt_id (𝕜 := ℝ) v).add_const x)
    exact ((apply ℝ ℝ (B x)).hasFDerivAt.comp v hi)
  have hF : ContinuousOn F.uncurry (S ×ˢ K) :=
    (hA.continuousOn.comp (continuous_fst.add continuous_snd).continuousOn hm).clm_apply
      (hB.comp continuous_snd).continuousOn
  have hD : ContinuousOn D.uncurry (S ×ˢ K) :=
    ((flipₗᵢ ℝ E P ℝ).continuous.comp_continuousOn
      ((hA.continuousOn_fderiv_of_isOpen ho le_rfl).comp
        (continuous_fst.add continuous_snd).continuousOn hm)).clm_apply
          (hB.comp continuous_snd).continuousOn
  have he : ContinuousOn (fun p ↦ fderiv ℝ (fun y ↦ F y p.2) p.1) (S ×ˢ K) :=
    hD.congr fun p hp ↦ (hd _ hp.2 _ hp.1).fderiv
  have ht := hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space (μ := volume)
    (F := F) hS hc hc.measure_lt_top.ne (Subset.refl K) hF
    (fun x hx v hv ↦ (hd x hx v hv).differentiableAt.differentiableWithinAt) he
  have hcst : HasFDerivAt (fun v ↦ ∫ x in K, F v x ∂volume) (0 : E →L[ℝ] ℝ) 0 :=
    (hasFDerivAt_const c (0:E) (𝕜 := ℝ)).congr_of_eventuallyEq (h.mono fun _ hv ↦ hv.2)
  have heq := congrArg (fun L : E →L[ℝ] ℝ ↦ L d) (ht.unique hcst)
  have h0 : (0:E) ∈ S := mem_of_mem_nhds hS
  have hI : IntegrableOn (fun x ↦ fderiv ℝ (fun v ↦ F v x) 0) K volume :=
    (he.comp (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun x : E ↦ ((0:E),x)) K (S ×ˢ K) from fun _ hx ↦ ⟨h0,hx⟩)).integrableOn_compact hc
  change (∫ x in K, fderiv ℝ (fun v ↦ F v x) 0) d = 0 at heq
  rw [ContinuousLinearMap.integral_apply hI] at heq
  have hzero : ∀ x ∉ K, fderiv ℝ A x d (B x) = 0 :=
    fun x hx ↦ by rw [hsupp x hx, map_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ hzero x (mt (@hs x) hx)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  refine Eq.trans (setIntegral_congr_fun hc.measurableSet ?_) heq
  intro x hx
  dsimp only
  rw [(hd x hx _ h0).fderiv]
  simp only [D,zero_add,flip_apply]

end KAWA.Elliptic
