module

public import PotentialIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Restriction of time derivatives, including the initial face -/

public section
namespace KAWA
open Set Filter
open scoped Topology

theorem restrict_time_deriv {T S t : ℝ} (h : T < S) (ht : t ∈ Ico 0 T)
    {f g : ℝ → ℝ} (he : EqOn f g (Ico 0 T)) (j : ℕ) :
    iteratedDerivWithin j f (Ico 0 S) t = iteratedDerivWithin j g (Ico 0 T) t := by
  have hu : Ico 0 S =ᶠ[𝓝 t] Ico 0 T := by
    filter_upwards [gt_mem_nhds ht.2] with s hs
    exact ⟨fun hp ↦ ⟨hp.1,hs⟩, fun hp ↦ ⟨hp.1,lt_trans hs h⟩⟩
  unfold iteratedDerivWithin
  rw [iteratedFDerivWithin_congr_set hu j,iteratedFDerivWithin_congr he ht j]

end KAWA
