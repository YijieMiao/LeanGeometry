module

public import LeanWorkspace.KAWA.ScalarEvolution
public import LeanWorkspace.KAWA.FlowClass
import LeanWorkspace.KAWA.LocalMetric
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.EReal.Basic

/-!
# KAWA Corollary 4.8, blowup of the scalar curvature

We use the obstruction at the endpoint of the class ray. Compactness in
space gives one point where every neighborhood has arbitrarily high scalar
curvature. Joint continuity on compact earlier time intervals places these
values arbitrarily close to the endpoint. The time limit is a left limsup.
-/

public section

namespace KAWA
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

private theorem unbounded_near_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {T : ℝ} {R : X × ℝ → ℝ} (hc : ContinuousOn R (univ ×ˢ Ico 0 T))
    (hu : ¬ ∃ A : ℝ, ∀ t ∈ Ico 0 T, ∀ y : X, R (y,t) ≤ A) :
    ∃ x : X, ∀ U ∈ 𝓝 x, ∀ s < T, ∀ A : ℝ,
      ∃ t ∈ Ico 0 T, s < t ∧ ∃ y ∈ U, A < R (y,t) := by
  have h : ∃ x : X, ∀ U ∈ 𝓝 x, ∀ A : ℝ, ∃ t ∈ Ico 0 T, ∃ y ∈ U, A < R (y,t) := by
    by_contra! h
    choose U hU A hA using h
    obtain ⟨S, _, hS⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ ↦ hU x)
    obtain ⟨B, hB⟩ := (S.finite_toSet.image A).bddAbove
    apply hu
    refine ⟨B, fun t ht y ↦ ?_⟩
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp (hS (mem_univ y))
    exact (hA x t ht y hy).trans (hB (mem_image_of_mem A hx))
  obtain ⟨x, hx⟩ := h
  refine ⟨x, fun U hU s hs A ↦ ?_⟩
  have hsub : Icc (0 : ℝ) s ⊆ Ico 0 T := fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hs⟩
  obtain ⟨B, hB⟩ := (isCompact_univ.prod isCompact_Icc).bddAbove_image
    (hc.mono (prod_mono_right hsub))
  obtain ⟨t, ht, y, hy, hty⟩ := hx U hU (max A B)
  refine ⟨t, ht, ?_, y, hy, (le_max_left _ _).trans_lt hty⟩
  apply lt_of_not_ge
  intro hts
  exact ((le_max_right A B).trans_lt hty).not_ge
    (hB (mem_image_of_mem R (show (y,t) ∈ univ ×ˢ Icc (0 : ℝ) s from
      ⟨mem_univ _, ht.1, hts⟩)))

private theorem limsup_top_of_tail {T : ℝ} {F : ℝ → EReal}
    (h : ∀ s < T, ∀ A : ℝ, ∃ t ∈ Ioo s T, (A : EReal) < F t) :
    limsup F (𝓝[<] T) = ⊤ := by
  rw [← top_le_iff, le_limsup_iff]
  intro a ha
  rw [(nhdsLT_basis T).frequently_iff]
  intro s hs
  obtain ⟨t,ht,hlt⟩ := h s hs a.toReal
  exact ⟨t, ht, (EReal.le_coe_toReal ha.ne).trans_lt hlt⟩

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}

/-- One fixed point works on all spatial neighborhoods and all left time tails.
This asserts scalar blowup without identifying the full singularity set. -/
theorem scalar_unbounded_near (hw : IsKahlerRicciFlow w₀ w T) (h₀ : IsKahler w₀)
    (hT : 0 < T)
    (he : classOf n X w₀ - (2 * Real.pi * T) • firstChernClass w₀ h₀ ∉ kahlerCone n X) :
    ∃ x : X, ∀ U ∈ 𝓝 x, ∀ s < T, ∀ A : ℝ, ∃ (t : ℝ) (ht : t ∈ Ico 0 T),
      s < t ∧ ∃ y ∈ U, A < scalarCurvature (w t) (hw.2.2.choose t ht) y := by
  obtain ⟨R, hc, hR, _⟩ := hw.scalar_heat
  have hu : ¬ ∃ A : ℝ, ∀ t ∈ Ico 0 T, ∀ y : X, R (y,t) ≤ A := by
    rintro ⟨A, hA⟩
    refine he (endpoint_kahler_of_scalar_upper hw h₀ hT (A := A) ?_)
    intro t ht y
    rw [← hR t ht y]
    exact hA t ht y
  obtain ⟨x, hx⟩ := unbounded_near_of_compact hc hu
  refine ⟨x, fun U hU s hs A ↦ ?_⟩
  obtain ⟨t, ht, hst, y, hy, hty⟩ := hx U hU s hs A
  exact ⟨t, ht, hst, y, hy, hty.trans_eq (hR t ht y)⟩

theorem scalar_unbounded_tail (hw : IsKahlerRicciFlow w₀ w T) (h₀ : IsKahler w₀)
    (hT : 0 < T)
    (he : classOf n X w₀ - (2 * Real.pi * T) • firstChernClass w₀ h₀ ∉ kahlerCone n X) :
    ∀ s < T, ∀ A : ℝ, ∃ (t : ℝ) (ht : t ∈ Ico 0 T),
      s < t ∧ ∃ y : X, A < scalarCurvature (w t) (hw.2.2.choose t ht) y := by
  obtain ⟨x, hx⟩ := scalar_unbounded_near hw h₀ hT he
  intro s hs A
  obtain ⟨t, ht, hst, y, _, hty⟩ := hx univ univ_mem s hs A
  exact ⟨t, ht, hst, y, hty⟩

/-- The limsup in Corollary 4.8. The supremum over the membership proof
restricts the expression to the solution domain, with value ⊥ off that domain. -/
theorem scalar_limsup_top (hw : IsKahlerRicciFlow w₀ w T) (h₀ : IsKahler w₀)
    (hT : 0 < T)
    (he : classOf n X w₀ - (2 * Real.pi * T) • firstChernClass w₀ h₀ ∉ kahlerCone n X) :
    limsup (fun t : ℝ ↦ ⨆ ht : t ∈ Ico 0 T, ⨆ x : X,
      (scalarCurvature (w t) (hw.2.2.choose t ht) x : EReal)) (𝓝[<] T) = ⊤ := by
  apply limsup_top_of_tail
  intro s hs A
  obtain ⟨t, ht, hst, y, hty⟩ := scalar_unbounded_tail hw h₀ hT he s hs A
  exact ⟨t, ⟨hst, ht.2⟩, (EReal.coe_lt_coe hty).trans_le
    (le_iSup_of_le ht (le_iSup_of_le y le_rfl))⟩

/-- For any solution that reaches the finite class time as its open endpoint,
the obstruction follows from the cone formula. No existence assertion enters. -/
theorem scalar_limsup_top_of_classTime (hw : IsKahlerRicciFlow w₀ w T) (h₀ : IsKahler w₀)
    (hT : 0 < T)
    (he : ENNReal.ofReal T = classTime n X w₀ (firstChernClass w₀ h₀)) :
    limsup (fun t : ℝ ↦ ⨆ ht : t ∈ Ico 0 T, ⨆ x : X,
      (scalarCurvature (w t) (hw.2.2.choose t ht) x : EReal)) (𝓝[<] T) = ⊤ := by
  apply scalar_limsup_top hw h₀ hT
  intro h
  exact he.not_lt (((classTime_spec n X w₀ h₀ _).2.1 T hT.le).mp h)

end KAWA
