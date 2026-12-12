module

public import LeanWorkspace.KAWA.FlowSpeed
import Mathlib.Tactic.Linarith

/-! # Two heat identities used in KAWA §3.4, up to the initial time -/

public section
namespace KAWA
open Set
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
variable [IsManifold 𝓘(ℂ, V(n)) ω X]
variable [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯
variable {T : ℝ} {w : ℝ → ↥(closedForms n X)} {w₀ χ : ↥(closedForms n X)}

theorem potential_heat (hw : IsKahlerRicciFlow w₀ w T) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (t : ℝ) (ht : t ∈ Ico 0 T) (x : X) :
    let hp := hw.2.2.choose t ht
    let φ := flowPotential hw.1 hw.2.2.choose Ω
    derivWithin (fun s ↦ φ s x) (Ico 0 T) t - complexLaplacian hp (φ t) x =
      kahlerLog (w t) Ω x - (n : ℝ) + metricTrace hp (w₀ + t • χ) x := by
  intro hp φ
  rw [(flowPotential_deriv hw.1 hw.2.2.choose Ω ht x).derivWithin (uniqueDiffOn_Ico _ _ t ht)]
  have h := congrArg (metricTrace hp) (hw.potential_form Ω hχ ht).symm
  rw [map_add] at h
  have hh : metricTrace hp (w₀ + t • χ) x + complexLaplacian hp (φ t) x = (n : ℝ) :=
    (congrArg (fun f : FunR ↦ f x) h).trans (metricTrace_self hp x)
  linarith only [hh]

/-- The Laplacian of the spatially constant term ±nt vanishes. -/
theorem combined_heat (hw : IsKahlerRicciFlow w₀ w T) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (t : ℝ) (ht : t ∈ Ico 0 T) (S : ℝ) (x : X) :
    let hp := hw.2.2.choose t ht
    let φ := flowPotential hw.1 hw.2.2.choose Ω
    let ψ := volumeLogRatio (kahlerVolume (w t) hp) Ω
    (derivWithin (fun s ↦ s * kahlerLog (w s) Ω x - φ s x - (n : ℝ) * s)
      (Ico 0 T) t - complexLaplacian hp (t • ψ - φ t) x = -metricTrace hp w₀ x) ∧
    (derivWithin (fun s ↦ (S - s) * kahlerLog (w s) Ω x + φ s x + (n : ℝ) * s)
      (Ico 0 T) t - complexLaplacian hp ((S - t) • ψ + φ t) x = metricTrace hp (w₀ + S • χ) x) := by
  intro hp φ ψ
  have hu := uniqueDiffOn_Ico 0 T t ht
  have hd := flowPotential_deriv hw.1 hw.2.2.choose Ω ht x
  have hL := hw.hasDerivWithinAt_kahlerLog Ω ht hp x
  have hi := (hasDerivAt_id' t).hasDerivWithinAt (s := Ico 0 T)
  have hn := hi.const_mul (n : ℝ)
  have h1 := (((hi.fun_mul hL).fun_sub hd).fun_sub hn).derivWithin hu
  have h2 := ((((hi.const_sub S).fun_mul hL).fun_add hd).fun_add hn).derivWithin hu
  have he := hw.potential_form Ω hχ ht
  constructor
  · rw [h1]
    change _ - complexLaplacian hp (t • volumeLogRatio (kahlerVolume (w t) hp) Ω - φ t) x = _
    linarith only [heat_first hp (φ t) t he Ω hχ x]
  · rw [h2]
    change _ - complexLaplacian hp ((S-t) • volumeLogRatio (kahlerVolume (w t) hp) Ω + φ t) x = _
    linarith only [heat_second hp (φ t) t he Ω hχ S x]

end KAWA
