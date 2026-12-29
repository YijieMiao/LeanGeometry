module

public import ESeq

/-! # Lifting small regular targets through a nonlinear map -/

public section
noncomputable section
namespace KAWA.Elliptic
open Filter Set Metric
open scoped Topology NNReal
set_option maxHeartbeats 1300000
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A local surjectivity argument for a nonlinear map between two
Banach spaces with possibly incomplete spaces of regular vectors. -/
theorem regular_image [CompleteSpace E]
    (F : E → Y) (L : E →L[ℝ] Y) (hz : F 0 = 0) (hd : HasStrictFDerivAt F L 0)
    (B : E → Prop) (S : Y → Prop) (hb : B 0)
    (hadd : ∀ {x z}, B x → B z → B (x+z))
    (hsub : ∀ {y w}, S y → S w → S (y-w))
    (hmap : ∀ᶠ x in 𝓝 (0 : E), B x → S (F x))
    (hinv : ∃ C : ℝ, 0 < C ∧ ∀ y, S y → ∃ x, B x ∧ L x = y ∧ ‖x‖ ≤ C*‖y‖)
    (U : E → Prop) (hu : ∀ᶠ x in 𝓝 (0 : E), U x) :
    ∀ᶠ y in 𝓝 (0 : Y), S y → ∃ x, U x ∧ x ∈ closure {x | B x} ∧ F x = y := by
  obtain ⟨C,hC,h⟩ := hinv
  have hi : ∀ᶠ x in 𝓝 (0 : E), B x → ∀ y, S y → ∃ z, B (x+z) ∧
      L z = y - F x ∧ ‖z‖ ≤ C*‖y - F x‖ := by
    filter_upwards [hmap] with x hx hbx y hy
    obtain ⟨z,hz',he,hb'⟩ := h _ (hsub hy (hx hbx))
    exact ⟨z,hadd hbx hz',he,hb'⟩
  filter_upwards [open_by_corrections F L hd hz B hb C hC S {x | U x} hu hi] with y hy sy
  obtain ⟨x,⟨hx,hx'⟩,he⟩ := hy sy
  exact ⟨x,hx,hx',he⟩

end KAWA.Elliptic
