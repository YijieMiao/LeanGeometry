module

public import ELeviCut
public import CTBarrier
import Mathlib.Tactic.Module
import all LeanGeometry.KahlerRicciFlow.ScalarEvolution

/-! # Preservation of the Levi lower bound under a smooth truncation -/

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

private theorem blend {A B L H P : Matrix (Fin n) (Fin n) ℂ} {r δ : ℝ}
    (hp : 0 ≤ P) (hd : 0 < δ) (hc : 0 < c) (hr : 0 ≤ r) (hs : r ≤ 1)
    (hw : 0 ≤ A + B + δ • P) (hu : c • P ≤ A + L) (hg : r • (L - B) ≤ H) :
    0 ≤ A + B + δ • P + H ∧ (r = 1 → c • P ≤ A + B + δ • P + H) := by
  have ht := hu.trans (le_add_of_nonneg_right (smul_nonneg hd.le hp))
  have he : (1-r) • (A + B + δ • P) + r • (A + L + δ • P) = A + B + δ • P + r • (L - B) := by
    module
  constructor
  · apply le_trans _ (add_le_add_right hg (A + B + δ • P))
    rw [← he]
    exact add_nonneg (smul_nonneg (sub_nonneg.mpr hs) hw)
      (smul_nonneg hr ((smul_nonneg hc.le hp).trans ht))
  · intro h
    have hb := add_le_add_right hg (A + B + δ • P)
    rw [← he,h,sub_self,zero_smul,zero_add,one_smul] at hb
    exact ht.trans hb

/-- At a pole the correction vanishes locally. On the affine tail the
whole original lower bound survives, uniformly in the nef perturbation. -/
theorem cut_bound (hp : IsKahler p)
    (hf : ∀ x, u x ≠ ⊥ → ContinuousAt u x ∧
      ContMDiffAt 𝓘(ℝ, Q) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (u y).unbotD 0) x)
    (hc : 0 < c)
    (hl : ∀ (e : Chart n X) z, z ∈ e.val.target → u (e.val.symm z) ≠ ⊥ →
      c • metricMatrix p e z ≤ metricMatrix α e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (u y).unbotD 0) ∘ e.val.symm)) z))
    {χ : ℝ → ℝ} (hs : ContDiff ℝ ∞ χ) (hn : ∀ x, 0 ≤ deriv χ x)
    (ho : ∀ x, deriv χ x ≤ 1) (hd : ∀ x, 0 ≤ deriv (deriv χ) x)
    {v g : FunR} {δ C : ℝ} (hδ : 0 < δ) (hv : IsKahler (α + ddC n X v + δ • p))
    (hg₀ : ∀ x, u x = ⊥ → ∀ᶠ y in 𝓝 x, g y = 0)
    (hg : ∀ x, u x ≠ ⊥ → ∀ᶠ y in 𝓝 x, g y = χ ((u y).unbotD 0 - v y + C))
    (e : Chart n X) (z : Q) (hz : z ∈ e.val.target) :
    let w := α + ddC n X v + δ • p + ddC n X g
    0 ≤ metricMatrix w e z ∧ (u (e.val.symm z) ≠ ⊥ →
      deriv χ ((u (e.val.symm z)).unbotD 0 - v (e.val.symm z) + C) = 1 →
      c • metricMatrix p e z ≤ metricMatrix w e z) := by
  dsimp only
  have ht := (e.val.continuousAt_symm hz).tendsto
  have hw := (metricMatrix_posDef hv e hz).posSemidef.nonneg
  rw [metricMatrix_add,metricMatrix_ddC _ e hz]
  by_cases hx : u (e.val.symm z) = ⊥
  · have he : (g ∘ e.val.symm) =ᶠ[𝓝 z] fun _ ↦ (0:ℝ) := ht.eventually (hg₀ _ hx)
    rw [((he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ))]
    refine ⟨?_,fun h ↦ (h hx).elim⟩
    have he₀ : leviMatrix (0 : Q →L[ℝ] Q →L[ℝ] ℝ) = 0 := map_zero (leviCLM n)
    simpa [fderiv_const,he₀] using hw
  have he : (g ∘ e.val.symm) =ᶠ[𝓝 z]
      fun y ↦ χ ((u (e.val.symm y)).unbotD 0 - v (e.val.symm y) + C) :=
    ht.eventually (hg _ hx)
  rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
  have hu : ContDiffAt ℝ ∞ ((fun y ↦ (u y).unbotD 0) ∘ e.val.symm) z := by
    let : IsManifold 𝓘(ℝ, Q) ∞ X := real_smooth_manifold
    have hmem := subset_maximalAtlas (I := 𝓘(ℝ, Q)) (n := ∞) e.property
    exact contMDiffAt_iff_contDiffAt.mp (((hf _ hx).2).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas hmem hz))
  rw [metricMatrix_add,metricMatrix_add,metricMatrix_smul,metricMatrix_ddC _ e hz] at hw ⊢
  have h := blend (metricMatrix_posDef hp e hz).posSemidef.nonneg hδ hc (hn _) (ho _) hw
    (hl e z hz hx) (levi_cut_sub (hu.of_le (by simp)) ((smooth_in_chart v e hz).of_le (by simp))
      C hs (hd _))
  exact ⟨h.1,fun _ ↦ h.2⟩

end KAWA.CT
