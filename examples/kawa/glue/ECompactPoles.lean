module

public import EFinitePoles
public import ECurrentPoles

/-! # A single potential regular along a prescribed compact set -/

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

open MeasureTheory

/-- A different logarithmic current may be supplied at each point, with
no uniformity of the lower bound. The compact set and the family determine
one strictly positive constant. The complement of a closed analytic set
need not be compact, so this does not establish finite selection there. -/
theorem compact_regular_barrier [PreconnectedSpace X] (hp : IsKahler p)
    {K : Set X} (hk : IsCompact K) (hne : K.Nonempty)
    (h : ∀ x ∈ K, ∃ (t : ℝ) (u : X → WithBot ℝ), 0 < t ∧
      Yau.RepresentsCurrent hp α t u ∧ (∀ y, LogModelAt n u y) ∧ u x ≠ ⊥) :
    ∃ (c : ℝ) (w : X → WithBot ℝ), 0 < c ∧ UpperSemicontinuous w ∧
      (∀ Ω : PositiveVolume n X, Integrable (fun x ↦ (w x).unbotD 0) (positiveVolumeMeasure hp Ω) ∧
        ∀ᵐ x ∂positiveVolumeMeasure hp Ω, w x ≠ ⊥) ∧
      (∀ x ∈ K, w x ≠ ⊥) ∧ IsAnalyticSubvariety Q {x | w x = ⊥} ∧
      (∀ x, w x ≠ ⊥ → ContinuousAt w x ∧
        ContMDiffAt 𝓘(ℝ,Q) 𝓘(ℝ,ℝ) ∞ (fun y ↦ (w y).unbotD 0) x) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → w (e.val.symm z) ≠ ⊥ →
        c • metricMatrix p e z ≤ metricMatrix α e z +
          leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (w y).unbotD 0) ∘ e.val.symm)) z) := by
  classical
  choose t v ht hc hm hf using fun x : K ↦ h x x.property
  let U (x : K) := {y | v x y ≠ ⊥}
  have ho (x : K) : IsOpen (U x) :=
    isOpen_ne_fun (continuous_iff_continuousAt.mpr fun y ↦ (hm x y).weak.continuousAt)
      continuous_const
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover U ho
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hf ⟨x,hx⟩⟩)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hi',_⟩ := mem_iUnion.mp hi
  obtain ⟨j,w,_,hj,_,hu,hL,he,hA,hf',hl⟩ := finite_log_barrier hp s v t
    (fun k _ ↦ ht k) (fun k _ ↦ hm k) (fun k _ ↦ (hc k).upper_of_log (hm k))
    ⟨i,hi',weakModel_dense (fun y ↦ (hm i y).weak) (hf i)⟩
  refine ⟨t j,w,hj,hu,hL,?_,hA,hf',hl⟩
  intro y hy hy'
  obtain ⟨k,hk'⟩ := mem_iUnion.mp (hs hy)
  obtain ⟨hks,hu'⟩ := mem_iUnion.mp hk'
  have hmem : y ∈ {z | w z = ⊥} := hy'
  rw [he] at hmem
  exact hu' (mem_iInter.mp (mem_iInter.mp hmem k) hks)

/-- In particular, if every point admits such a current, the original
class has a smooth Kähler representative. The individual positive
constants may tend to zero over the indexing family. -/
theorem kahler_of_pointwise_currents [ConnectedSpace X] (hp : IsKahler p)
    (h : ∀ x : X, ∃ (t : ℝ) (u : X → WithBot ℝ), 0 < t ∧
      Yau.RepresentsCurrent hp α t u ∧ (∀ y, LogModelAt n u y) ∧ u x ≠ ⊥) :
    ∃ g : FunR, IsKahler (α + ddC n X g) ∧ classOf n X (α + ddC n X g) = classOf n X α := by
  obtain ⟨c,w,hc,_,_,hf,_,hs,hl⟩ := compact_regular_barrier hp isCompact_univ univ_nonempty
    (fun x _ ↦ h x)
  let g : FunR := ⟨fun x ↦ (w x).unbotD 0,fun x ↦ (hs x (hf x (mem_univ x))).2⟩
  refine ⟨g,?_,(class_eq_iff n X _ _).mpr ⟨g,rfl⟩⟩
  intro e z hz
  apply (positive_iff_posDef (metricMatrix_isHermitian _ e hz) (metricMatrix_eval _ e hz)).mpr
  have hle : metricMatrix (c • p) e z ≤ metricMatrix (α + ddC n X g) e z := by
    rw [metricMatrix_smul,metricMatrix_add,metricMatrix_ddC _ _ hz]
    exact hl e z hz (hf _ (mem_univ _))
  have hpos := (metricMatrix_posDef (hp.smul hc) e hz).add_posSemidef (Matrix.le_iff.mp hle)
  rwa [add_sub_cancel] at hpos

end KAWA.CT
