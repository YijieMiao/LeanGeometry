module

public import RuledBasis
public import LeanGeometry.Geometry.Kahler.Nef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Nef and big boundary classes on the one-point blowup

Add arbitrary positive multiples of the anticanonical class to test
the two weak cone inequalities. The square rules out the fiber ray.
-/

public section
noncomputable section
namespace KAWA.Ruled
open scoped Manifold ContDiff
set_option maxHeartbeats 1300000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

/-- On this surface the non-Kähler, nef and big classes are positive
multiples of the pullback of the hyperplane class. -/
theorem nef_big_boundary_ray {p β : ↥(closedForms 2 Surface)} (hp : IsKahler p)
    (hn : IsNef 2 Surface (classOf 2 Surface β))
    (ht : 0 < topPowerIntegral hp β)
    (hk : classOf 2 Surface β ∉ kahlerCone 2 Surface) :
    ∃ s : ℝ, 0 < s ∧ classOf 2 Surface ((2*s) • ambientForm) = classOf 2 Surface β := by
  obtain ⟨⟨x,y⟩,hc,_⟩ := coordinates (classOf 2 Surface β)
  change classOf 2 Surface β = x • a + y • b at hc
  have h (r : ℝ) (hr : 0 < r) : 0 < -(y-r) ∧ -(y-r) < x+3*r := by
    have hK : (3*r) • a + (-r) • b ∈ kahlerCone 2 Surface :=
      (cone _ _).mpr (by constructor <;> linarith)
    have h' := nef_add_kahler 2 Surface _ _ hn hK
    rw [hc,show x • a + y • b + ((3*r) • a + (-r) • b) =
      (x+3*r) • a + (y-r) • b by module,cone] at h'
    exact h'
  have hy : 0 ≤ -y := by
    by_contra! hneg
    linarith only [(h (y/2) (by linarith)).1,hneg]
  have hx : -y ≤ x := by
    by_contra! hneg
    linarith only [(h ((-y-x)/4) (by linarith)).2,hneg]
  have hs : -y < x := by
    refine hx.lt_of_ne ?_
    intro he
    rw [square hp hc,← he,neg_sq,sub_self] at ht
    exact lt_irrefl _ ht
  have hz : y = 0 := by
    by_contra hne
    exact hk ((cone x y).mpr ⟨hy.lt_of_ne (Ne.symm (neg_ne_zero.mpr hne)),hs⟩ |>
      fun hK ↦ hc.symm ▸ hK)
  have hx' : 0 < x := hy.trans_lt hs
  refine ⟨x / (4 * Real.pi),by positivity,?_⟩
  rw [hc,hz,zero_smul,add_zero,a,map_smul,smul_smul]
  rw [show 2 * (x / (4 * Real.pi)) = x * (2 * Real.pi)⁻¹ by field_simp; ring]

end KAWA.Ruled
