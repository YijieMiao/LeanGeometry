module

public import LeanWorkspace.KAWA.TraceEvolution
public import LeanWorkspace.KAWA.BarrierHessian
public import LeanWorkspace.KAWA.SingularComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The reverse trace at the weighted maximum in (5.7)
Use the original time r and multiply the test function in the notes by a > 0.
The derivative of the time-dependent log scale contributes −a/(1+r). -/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology ComplexOrder MatrixOrder

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ χ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t ε : ℝ}
  {u : X → ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯

theorem normalized_max_reverse [NeZero n] (h₀ : IsKahler w₀) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (hu : Continuous u)
    (hreg : ∀ x, 0 < u x → ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ u) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → 0 < u (e.val.symm z) →
      ε • metricMatrix w₀ e z ≤ metricMatrix χ e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ u) ∘ e.val.symm)) z)) :
    ∃ a R : ℝ, 0 < a ∧ 0 < R ∧ ∀ (T : ℝ) (w : ℝ → ↥(closedForms n X))
      (hw : IsKahlerRicciFlow w₀ w T) (t : ℝ) (ht : t ∈ Ioo 0 T) (x : X), 0 < u x →
        (∀ y, 0 < u y → ∀ r ∈ Icc 0 t,
          Real.log (u y) + (n * Real.log (1+r) - kahlerLog (w r) Ω y +
            a * (Real.log (metricTrace h₀ (w r) y) - Real.log (1+r))) ≤
          Real.log (u x) + (n * Real.log (1+t) - kahlerLog (w t) Ω x +
            a * (Real.log (metricTrace h₀ (w t) x) - Real.log (1+t)))) →
        (1+t) * metricTrace (hw.2.2.choose t ⟨ht.1.le,ht.2⟩) w₀ x ≤ R := by
  obtain ⟨D,hD,hheat⟩ := log_trace_heat h₀
  let a := ε / (D+1)
  have ha : 0 < a := div_pos hε (by linarith)
  have heq : a * (D+1) = ε := div_mul_cancel₀ _ (by linarith : D+1 ≠ 0)
  refine ⟨a,(n:ℝ) / a,ha,div_pos (Nat.cast_pos.mpr (NeZero.pos n)) ha,?_⟩
  intro T w hw t ht x hx hm
  let hp := hw.2.2.choose t ⟨ht.1.le, ht.2⟩
  have ht' : 0 < 1+t := add_pos one_pos ht.1
  have hd := ((hasDerivAt_id' t).const_add 1).log ht'.ne'
  have hl := (((hw.hasDerivWithinAt_trace h₀ ⟨ht.1.le,ht.2⟩ hp x).hasDerivAt
    (Ico_mem_nhds ht.1 ht.2)).log (metricTrace_pos h₀ hp x).ne').differentiableAt.hasDerivAt
  have hd' := left_deriv_nonneg_at_max ht.1 ((((hd.const_mul (n:ℝ)).fun_sub
    (hw.hasDerivAt_kahlerLog Ω ht hp x)).fun_add
      ((hl.fun_sub hd).const_mul a)).hasDerivWithinAt)
    (fun s hs ↦ le_of_add_le_add_left (hm x hx s hs))
  let F := volumeLogRatio (kahlerVolume (w t) hp) Ω
  let G := logMetricTrace h₀ hp
  have hmin : IsLocalMin (fun y ↦ (F - a • G) y - (Real.log ∘ u) y) x := by
    filter_upwards [hu.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    have h := hm y hy t ⟨ht.1.le,le_rfl⟩
    rw [kahlerLog_eq hp Ω] at h
    change F x - a * Real.log (metricTrace h₀ (w t) x) - Real.log (u x) ≤
      F y - a * Real.log (metricTrace h₀ (w t) y) - Real.log (u y)
    unfold F
    linarith only [h]
  have hshift : w₀ + (1:ℝ) • (χ - w₀) = χ := by rw [one_smul]; abel
  have hL := barrier_trace_lower_at_min (U := {y | 0 < u y}) (w₀ := w₀) (S := 1)
    (χ := χ - w₀) (ε := ε) hp hx (hreg x hx) (F - a • G) hmin (by
      rw [hshift]
      exact hbar)
  rw [hshift,map_sub,map_smul] at hL
  change ε * metricTrace hp w₀ x ≤ metricTrace hp χ x +
    (complexLaplacian hp F x - a * complexLaplacian hp G x) at hL
  have he := neg_scalar_sub_laplacian_log hp Ω hχ x
  have hb := hheat _ _ hw t ht x
  dsimp only at hb
  have htr : a * metricTrace hp w₀ x ≤ (n : ℝ) * (1+t)⁻¹ := by
    rw [one_div] at hd'
    unfold F G at hL
    linarith only [hd',hL,he,mul_le_mul_of_nonneg_left hb ha.le,
      congrArg (fun c ↦ c * metricTrace hp w₀ x) heq,mul_pos ha (inv_pos.mpr ht')]
  rw [le_div_iff₀ ha]
  have h := mul_le_mul_of_nonneg_left htr ht'.le
  rw [mul_left_comm (1+t) (n:ℝ),mul_inv_cancel₀ ht'.ne',mul_one] at h
  linarith only [h]

end KAWA
