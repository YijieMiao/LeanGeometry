module

public import ECutBound
public import ECutSmooth
public import ECut
public import LeanGeometry.Geometry.Kahler.Nef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # Nef perturbations with uniform strict positivity on superlevel sets -/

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

variable {u : X → WithBot ℝ} {c : ℝ}

/-- Given a strict barrier, for every fixed real threshold its entire
superlevel set retains the same matrix lower bound for all positive
perturbations of the class. The auxiliary smooth potential may vary. -/
theorem strict_superlevel (hp : IsKahler p) (ha : IsNef n X (classOf n X α))
    (hu : UpperSemicontinuous u)
    (hf : ∀ x, u x ≠ ⊥ → ContinuousAt u x ∧
      ContMDiffAt 𝓘(ℝ, Q) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (u y).unbotD 0) x)
    (hc : 0 < c)
    (hl : ∀ (e : Chart n X) z, z ∈ e.val.target → u (e.val.symm z) ≠ ⊥ →
      c • metricMatrix p e z ≤ metricMatrix α e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (u y).unbotD 0) ∘ e.val.symm)) z))
    (a : ℝ) (δ : ℝ) (hd : 0 < δ) :
    ∃ w : ↥(closedForms n X), IsKahler w ∧ classOf n X w = classOf n X (α + δ • p) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → (a : WithBot ℝ) ≤ u (e.val.symm z) →
        c • metricMatrix p e z ≤ metricMatrix w e z := by
  obtain ⟨χ,hs,hn,ho,hχ,hz,ht⟩ := exists_convex_cut
  obtain ⟨v,hv⟩ := (nef_iff n X _ _ hp).mp ha (δ/2) (half_pos hd)
  obtain ⟨B,hB⟩ := (isCompact_range v.contMDiff.continuous).bddAbove
  let C := B + 1 - a
  obtain ⟨g,hg₀,hg⟩ := smooth_cut_potential hu hf hs hz v C
  have h := cut_bound hp hf hc hl hs hn ho hχ (half_pos hd) hv hg₀ hg
  let w := α + ddC n X v + (δ/2) • p + ddC n X g
  refine ⟨w + (δ/2) • p,?_,?_,?_⟩
  · intro e z he
    apply (positive_iff_posDef (metricMatrix_isHermitian _ e he) (metricMatrix_eval _ e he)).mpr
    rw [metricMatrix_add,add_comm]
    exact (metricMatrix_posDef (hp.smul (half_pos hd)) e he).add_posSemidef
      (Matrix.nonneg_iff_posSemidef.mp (h e z he).1)
  · refine (class_eq_iff n X _ _).mpr ⟨v + g,?_⟩
    unfold w
    rw [map_add,show δ • p = (δ/2) • p + (δ/2) • p by rw [← add_smul,add_halves]]
    abel
  · intro e z he hx
    have hfin := (lt_of_lt_of_le (WithBot.bot_lt_coe a) hx).ne'
    have hh : a ≤ (u (e.val.symm z)).unbotD 0 := by
      obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp hfin
      rw [← hr] at hx ⊢
      exact WithBot.coe_le_coe.mp hx
    rw [metricMatrix_add]
    apply le_trans _ (le_add_of_nonneg_right
      (metricMatrix_posDef (hp.smul (half_pos hd)) e he).posSemidef.nonneg)
    apply (h e z he).2 hfin
    apply ht
    have hle : v (e.val.symm z) ≤ B := hB (mem_range_self _)
    unfold C
    linarith

end KAWA.CT
