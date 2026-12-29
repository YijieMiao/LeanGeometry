module

public import EPairJet
public import EMaxBot
public import CTExterior

/-! # Smooth gluing on the complement of the common poles -/

public section
noncomputable section
namespace KAWA.CT
open Filter Set Function IsManifold
open scoped Manifold Topology ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 2100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)}
local notation "Q" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Q), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- Chartwise regularity and lower bound, allowing arbitrary behavior of
the real representative on the closed set of poles. -/
@[expose] def RegularBound (p α : ↥(closedForms n X)) (c : ℝ) (u : X → WithBot ℝ) : Prop :=
  Continuous u ∧ ∀ (e : Chart n X) z, z ∈ e.val.target → u (e.val.symm z) ≠ ⊥ →
    ChartLower (metricMatrix α e z) (c • metricMatrix p e z) z
      ((fun y ↦ (u y).unbotD 0) ∘ e.val.symm)

variable {c : ℝ} {u v : X → WithBot ℝ}

theorem regularBound_of_model (hm : ∀ x, LogModelAt n u x)
    (hl : ∀ x, UpperLeviAt p α c u x) : RegularBound p α c u := by
  refine ⟨continuous_iff_continuousAt.mpr (fun x ↦ (hm x).weak.continuousAt),?_⟩
  intro e z hz hx
  refine ⟨?_,(upperLevi_iff hm).mp hl e z hz hx⟩
  let : IsManifold 𝓘(ℝ,Q) ∞ X := real_smooth_manifold
  have hmem := subset_maximalAtlas (I := 𝓘(ℝ,Q)) (n := ∞) e.property
  exact contMDiffAt_iff_contDiffAt.mp (((hm _).smooth hx).comp z
    (contMDiffAt_symm_of_mem_maximalAtlas hmem hz))

omit [T2Space X] [CompactSpace X] in
theorem RegularBound.smooth (h : RegularBound p α c u) (x : X) (hx : u x ≠ ⊥) :
    ContMDiffAt 𝓘(ℝ,Q) 𝓘(ℝ,ℝ) ∞ (fun y ↦ (u y).unbotD 0) x := by
  let : IsManifold 𝓘(ℝ,Q) ∞ X := real_smooth_manifold
  rw [contMDiffAt_iff_source,ModelWithCorners.range_eq_univ,
    contMDiffWithinAt_univ,contMDiffAt_iff_contDiffAt]
  let e := achart Q x
  have hx' : x ∈ e.val.source := mem_chart_source _ _
  exact (h.2 e _ (e.val.map_source hx') (by rwa [e.val.left_inv hx'])).1

omit [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ,Fin n → ℂ) ω X] in
/-- No matching of singularity weights, divisors, or remainders is needed.
The output only promises regularity off its poles. -/
theorem RegularBound.pair (hu : RegularBound p α c u) (hv : RegularBound p α c v) :
    ∃ w : X → WithBot ℝ, RegularBound p α c w ∧ (∀ x, u x ≤ w x) ∧
      ∀ x, w x = ⊥ ↔ u x = ⊥ ∧ v x = ⊥ := by
  obtain ⟨χ,k,M,hs,hn,ho,hc,hM,hp₀,hle,hfin,hl,hr⟩ := exists_smooth_pair
  refine ⟨fun x ↦ M (u x) (v x),⟨hM.comp (hu.1.prodMk hv.1),?_⟩,
    fun x ↦ hle _ _,fun x ↦ hp₀ _ _⟩
  intro e z hz hx
  have h := e.val.continuousAt_symm hz
  exact pair_jet hs hn ho hc hp₀ hfin hl hr (hu.1.continuousAt.comp h)
    (hv.1.continuousAt.comp h) (hu.2 e z hz) (hv.2 e z hz) hx

omit [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ,Fin n → ℂ) ω X] in
/-- Preserve an arbitrary first branch as a global minorant through the
entire iteration. This is useful even when later branches have no known
integrability properties. -/
theorem RegularBound.finite_inter {ι : Type*} (hu : RegularBound p α c u)
    (s : Finset ι) (v : ι → X → WithBot ℝ) (hv : ∀ i ∈ s, RegularBound p α c (v i)) :
    ∃ w : X → WithBot ℝ, RegularBound p α c w ∧ (∀ x, u x ≤ w x) ∧
      ∀ x, w x = ⊥ ↔ u x = ⊥ ∧ ∀ i ∈ s, v i x = ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨u,hu,fun _ ↦ le_rfl,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨w,hw,hle,he⟩ := ih (fun j hj ↦ hv j (Finset.mem_insert_of_mem hj))
    obtain ⟨g,hg,hl,hh⟩ := hw.pair (hv i (Finset.mem_insert_self _ _))
    refine ⟨g,hg,fun x ↦ (hle x).trans (hl x),fun x ↦ ?_⟩
    rw [hh,he,Finset.forall_mem_insert,and_assoc]
    exact and_congr_right fun _ ↦ and_comm

end KAWA.CT
