module

public import DifferentialGeometry.Analysis.Schauder.Elliptic.LegendreSystemHigherRegularity

/-! # Translation of compactly supported tests in the Euler–Lagrange equation

The forcing is constant, so testing against a translated section leaves
the right side unchanged. The translated flux is integrated over the
original compact support, which permits differentiation in the parameter. -/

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

/-- For all sufficiently small translations, testing the weak equation
against the corresponding translated test gives a fixed-domain identity. -/
theorem translated_test (ho : IsOpen U) (A : E → P →L[ℝ] ℝ) (g : W)
    (hw : ∀ ζ : E → W, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U →
      (∫ x in U, A x (fderiv ℝ ζ x)) = -(∫ x in U, ⟪ζ x, g⟫_ℝ))
    (ζ : E → W) (hz : ContDiff ℝ 1 ζ) (hc : HasCompactSupport ζ) (hs : tsupport ζ ⊆ U) :
    ∀ᶠ v : E in 𝓝 0, (∀ x ∈ tsupport ζ, v + x ∈ U) ∧
      (∫ x in tsupport ζ, A (v + x) (fderiv ℝ ζ x)) = -(∫ x in U, ⟪ζ x,g⟫_ℝ) := by
  have hsub : ({0} : Set E) ×ˢ tsupport ζ ⊆ (fun p : E × E ↦ p.1 + p.2) ⁻¹' U := by
    rintro ⟨v,x⟩ ⟨hv,hx⟩
    change v = 0 at hv
    change v + x ∈ U
    rw [hv,zero_add]
    exact hs hx
  obtain ⟨D,K,hD,_,h0,hK,hDK⟩ := generalized_tube_lemma isCompact_singleton
    (show IsCompact (tsupport ζ) from hc)
    (ho.preimage (continuous_fst.add continuous_snd)) hsub
  filter_upwards [hD.mem_nhds (h0 (mem_singleton (0 : E)))] with v hv
  have hmove : ∀ x ∈ tsupport ζ, v + x ∈ U :=
    fun x hx ↦ hDK (a := (v,x)) ⟨hv,hK hx⟩
  refine ⟨hmove,?_⟩
  let η (x : E) := ζ (-v + x)
  have hη : ContDiff ℝ 1 η := hz.comp (contDiff_const.add contDiff_id)
  have hK' : IsCompact ((fun x ↦ v + x) '' tsupport ζ) :=
    hc.image (continuous_const.add continuous_id)
  have hη' : tsupport η ⊆ (fun x ↦ v + x) '' tsupport ζ := by
    refine closure_minimal ?_ hK'.isClosed
    exact fun x hx ↦ ⟨-v + x, subset_tsupport ζ hx, add_neg_cancel_left _ _⟩
  have hs' : tsupport η ⊆ U := hη'.trans (image_subset_iff.mpr fun x hx ↦ hmove x hx)
  have h := hw η hη (hK'.of_isClosed_subset (isClosed_tsupport _) hη') hs'
  have hd {f : E → W} {x : E} (hx : x ∉ tsupport f) : fderiv ℝ f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (tsupport_fderiv_subset ℝ h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
        (f := fun x ↦ A x (fderiv ℝ η x))
        (fun x hx ↦ by rw [hd (mt (@hs' x) hx),map_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
        (f := fun x ↦ ⟪η x,g⟫_ℝ)
        (fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport (mt (@hs' x) hx), inner_zero_left]),
      ← integral_add_left_eq_self (fun x ↦ A x (fderiv ℝ η x)) v,
      ← integral_add_left_eq_self (fun x ↦ ⟪η x,g⟫_ℝ) v] at h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport ζ)
        (f := fun x ↦ A (v + x) (fderiv ℝ ζ x)) (fun x hx ↦ by rw [hd hx,map_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
        (f := fun x ↦ ⟪ζ x,g⟫_ℝ)
        (fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx), inner_zero_left])]
  simpa only [η, fderiv_comp_add_left, neg_add_cancel_left] using h

end KAWA.Elliptic
