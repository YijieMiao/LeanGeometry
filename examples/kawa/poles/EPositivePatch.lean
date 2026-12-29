module

public import EPatchMass
public import RNull

/-! # A patch with a uniform lower bound detects positive intersection -/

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

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y] [T2Space Y] [CompactSpace Y]
  {b : ↥(closedForms m Y)}
local notation "P" => (Fin m → ℂ)
local notation "F" => C^ω⟮𝓘(ℂ,P), Y; 𝓘(ℂ,Q), X⟯

/-- Uniform domination on a fixed patch suffices as the nef perturbation
goes to zero. The constants and the patch are chosen before δ. -/
theorem positive_of_patch (hp : IsKahler p) (hb : IsKahler b) (f : F) {y : Y}
    (h : Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f y)) {U : Set X} (ho : IsOpen U)
    (hU : f y ∈ U) {D : ℝ} (hD : 0 < D)
    (ha : ∀ δ : ℝ, 0 < δ → ∃ w : ↥(closedForms n X), IsKahler w ∧
      classOf n X w = classOf n X (α + δ • p) ∧
      ∀ (i : Chart n X) z, z ∈ i.val.target → i.val.symm z ∈ U →
        D • metricMatrix p i z ≤ metricMatrix w i z) :
    0 < topPowerIntegral hb (holomorphicPull f α) := by
  obtain ⟨A,hA,hq⟩ := uniform_patch_integral hp hb f h ho hU hD
  obtain ⟨q,_,he⟩ := topPowerIntegral_polynomial hb (holomorphicPull f α) (holomorphicPull f p)
  have hs : Ioi (0 : ℝ) ⊆ {t | A ≤ q.eval t} := by
    intro t ht
    obtain ⟨w,hw,hc,hd⟩ := ha t ht
    change A ≤ q.eval t
    rw [he]
    have hh : classOf m Y (holomorphicPull f w) =
        classOf m Y (holomorphicPull f α + t • holomorphicPull f p) := by
      rw [map_add,map_smul,← holomorphicPullClass_apply,← holomorphicPullClass_apply,
        ← holomorphicPullClass_apply,hc,map_add,map_smul,map_add,map_smul]
    rw [← topPowerIntegral_eq_of_class_eq hb hh]
    exact hq w hw hd
  have hc := closure_minimal hs (isClosed_le continuous_const q.continuous)
  rw [closure_Ioi] at hc
  have hh : A ≤ q.eval 0 := hc (Set.mem_Ici.mpr le_rfl)
  rw [he,zero_smul,add_zero] at hh
  exact lt_of_lt_of_le hA hh

end KAWA.CT
