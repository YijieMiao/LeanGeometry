module

public import LeanWorkspace.KAWA.CurvatureNorm
public import LeanWorkspace.KAWA.ScalarBlowup

/-!
# KAWA singularity formation set and Corollary 4.8

The regularity condition uses a single bound on the full curvature,
uniform in time and over every chart above the spatial neighborhood.
-/

public section
namespace KAWA
open Set Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

/-- The singularity formation set Σ of p. 28. Each tensor norm is the
Hilbert–Schmidt norm in an arbitrary orthonormal frame for the evolving metric. -/
@[expose] def singularitySet (w : ℝ → ↥(closedForms n X)) (T : ℝ) : Set X :=
  univ \ {x : X | ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ico 0 T, ∀ (e : Chart n X) (z : Fin n → ℂ), z ∈ e.val.target →
        e.val.symm z ∈ U → curvatureNorm (w t) e z ≤ C}

theorem isClosed_singularitySet (w : ℝ → ↥(closedForms n X)) (T : ℝ) :
    IsClosed (singularitySet w T) := by
  apply isClosed_univ.sdiff
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨U,hx,ho,hU⟩
  exact mem_of_superset (ho.mem_nhds hx) fun _ hy ↦ ⟨U,hy,ho,hU⟩

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}

/-- The elementary direction in Proposition 4.7. The same neighborhood
also gives a two-sided scalar bound over the entire solution interval. -/
theorem scalar_bound_of_notMem_singularitySet (hw : IsKahlerRicciFlow w₀ w T)
    {x : X} (hx : x ∉ singularitySet w T) :
    ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ ∃ C : ℝ, 0 < C ∧
      ∀ t (ht : t ∈ Ico 0 T), ∀ y ∈ U, |scalarCurvature (w t) (hw.2.2.choose t ht) y| ≤ C := by
  simp only [singularitySet, Set.mem_sdiff, mem_univ, mem_ofPred_eq, true_and, not_not] at hx
  obtain ⟨U,hx,ho,C,hC,h⟩ := hx
  refine ⟨U,hx,ho,max C ((n : ℝ)^2 * C), hC.trans_le (le_max_left _ _), ?_⟩
  intro t ht y hy
  let e : Chart n X := ⟨chartAt (Fin n → ℂ) y, chart_mem_atlas _ y⟩
  have hye : y ∈ e.val.source := mem_chart_source _ _
  have hty := scalarCurvature_abs_le_curvatureNorm (hw.2.2.choose t ht) e (e.val.map_source hye)
  rw [e.val.left_inv hye] at hty
  exact (hty.trans (mul_le_mul_of_nonneg_left
    (h t ht e _ (e.val.map_source hye) ((e.val.left_inv hye).symm ▸ hy)) (sq_nonneg _))).trans
      (le_max_right _ _)

/-- A point witnessing scalar blowup in all neighborhoods belongs to Σ. -/
theorem singularitySet_nonempty (hw : IsKahlerRicciFlow w₀ w T) (h₀ : IsKahler w₀)
    (hT : 0 < T)
    (he : classOf n X w₀ - (2 * Real.pi * T) • firstChernClass w₀ h₀ ∉ kahlerCone n X) :
    (singularitySet w T).Nonempty := by
  obtain ⟨x,hx⟩ := scalar_unbounded_near hw h₀ hT he
  refine ⟨x, ?_⟩
  by_contra h
  obtain ⟨U,hxU,ho,C,_,hc⟩ := scalar_bound_of_notMem_singularitySet hw h
  obtain ⟨t,ht,_,y,hy,hgt⟩ := hx U (ho.mem_nhds hxU) 0 hT C
  exact hgt.not_ge ((le_abs_self _).trans (hc t ht y hy))

/-- Corollary 4.8 for a flow at a finite non-Kähler endpoint of the class ray. -/
theorem singularity_and_scalar_blowup (hw : IsKahlerRicciFlow w₀ w T) (h₀ : IsKahler w₀)
    (hT : 0 < T)
    (he : classOf n X w₀ - (2 * Real.pi * T) • firstChernClass w₀ h₀ ∉ kahlerCone n X) :
    (singularitySet w T).Nonempty ∧
      limsup (fun t : ℝ ↦ ⨆ ht : t ∈ Ico 0 T, ⨆ x : X,
        (scalarCurvature (w t) (hw.2.2.choose t ht) x : EReal)) (𝓝[<] T) = ⊤ :=
  ⟨singularitySet_nonempty hw h₀ hT he, scalar_limsup_top hw h₀ hT he⟩

end KAWA
