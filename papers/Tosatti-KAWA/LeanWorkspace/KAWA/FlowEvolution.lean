module

public import LeanWorkspace.KAWA.FlowEquation
public import LeanWorkspace.KAWA.RicciContraction
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Abel

/-! # Evolution of the logarithmic volume under the Kähler–Ricci flow

The determinant derivative is applied to the actual coefficients of the
solution of (1.1). Within derivatives retain the right derivative at zero.
-/

public section

namespace KAWA

open Set Filter
open scoped Matrix.Norms.Elementwise Manifold ContDiff ComplexOrder Topology

variable {n : ℕ} {T t : ℝ}
local notation "V(" m ")" => (Fin m → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- Jacobi's formula for a curve on an arbitrary time set. -/
theorem hasDerivWithinAt_det {A : ℝ → M} {B : M} {s : Set ℝ}
    (hd : HasDerivWithinAt A B s t) (hi : IsUnit (A t).det) :
    HasDerivWithinAt (fun y ↦ (A y).det) ((A t).det * ((A t)⁻¹ * B).trace) s t := by
  have hdet : ContDiffAt ℝ ∞ (fun m : M ↦ m.det) (A t) := by
    have he : ContDiffAt ℝ ∞ (fun m : M ↦ (m : Fin n → Fin n → ℂ)) (A t) := contDiffAt_id
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦
      contDiffAt_pi.mp (contDiffAt_pi.mp he (σ i)) i)
  have hj := fderiv_det_apply (f := id) (e := A t) differentiableAt_id hi B
  have hid : fderiv ℝ (@id M) (A t) B = B := by
    exact congrArg (fun F : M →L[ℝ] M ↦ F B) (fderiv_id (𝕜 := ℝ) (x := A t))
  have he : fderiv ℝ (fun y : M ↦ y.det) (A t) B = (A t).det * ((A t)⁻¹ * B).trace :=
    hj.trans (congrArg (fun u : M ↦ (A t).det * ((A t)⁻¹ * u).trace) hid)
  rw [← he]
  exact (hdet.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt t hd

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ b χ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}

/-- The formula for the Laplacian of the logarithmic ratio is a static
identity at each Kähler metric. -/
theorem neg_scalar_sub_laplacian_log (hp : IsKahler b) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (x : X) :
    -scalarCurvature b hp x - complexLaplacian hp (volumeLogRatio (kahlerVolume b hp) Ω) x =
      metricTrace hp χ x := by
  have he : -ricciForm b hp - ddC n X (volumeLogRatio (kahlerVolume b hp) Ω) = χ := by
    rw [← ricciVolume_sub, hχ, ricciForm]
    abel
  have h := congrArg (metricTrace hp) he
  rw [sub_eq_add_neg (-ricciForm b hp), ← neg_one_smul ℝ (ricciForm b hp), ← neg_one_smul ℝ (ddC n X _),
    map_add, map_smul, map_smul, neg_one_smul, neg_one_smul] at h
  rw [← h]
  exact sub_eq_add_neg _ _

namespace IsKahlerRicciFlow

/-- Evaluation on basis pairs commutes with the within derivative. -/
theorem hasDerivWithinAt_metricMatrix (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ico 0 T)
    (hp : IsKahler (w t)) (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) :
    HasDerivWithinAt (fun s ↦ metricMatrix (w s) e z)
      (-metricMatrix (ricciForm (w t) hp) e z) (Ico 0 T) t := by
  obtain ⟨_, _, _, hd⟩ := hw
  refine hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_pi.mpr fun j ↦ ?_
  have h (v : V(n)) : HasDerivWithinAt
      (fun s ↦ (((w s).val e z ![Pi.single i 1,v] / 2 : ℝ) : ℂ))
      ((-(ricciForm (w t) hp).val e z ![Pi.single i 1,v] / 2 : ℝ) : ℂ) (Ico 0 T) t := by
    have he : HasDerivWithinAt (fun s ↦ (w s).val e z ![Pi.single i 1,v])
        (-(ricciForm (w t) hp).val e z ![Pi.single i 1,v]) (Ico 0 T) t :=
      (ContinuousAlternatingMap.apply ℝ V(n) ℝ ![Pi.single i 1,v]).hasFDerivAt.comp_hasDerivWithinAt t
        (hd t ht e z hz)
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t (he.div_const 2)
  have h' := (h (Complex.I • Pi.single j 1)).add ((h (Pi.single j 1)).mul_const Complex.I)
  rw [Matrix.neg_apply, metricMatrix, Matrix.of_apply, neg_add, ← neg_mul, ← Complex.ofReal_neg,
    ← Complex.ofReal_neg, ← neg_div, ← neg_div]
  exact h'

/-- The derivative of the volume density in a fixed holomorphic chart. -/
theorem hasDerivWithinAt_det_re (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ico 0 T)
    (hp : IsKahler (w t)) (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) :
    HasDerivWithinAt (fun s ↦ (metricMatrix (w s) e z).det.re)
      ((metricMatrix (w t) e z).det.re * (-scalarCurvature (w t) hp (e.val.symm z)))
      (Ico 0 T) t := by
  have hd := hasDerivWithinAt_det (hw.hasDerivWithinAt_metricMatrix ht hp e hz)
    (isUnit_iff_ne_zero.mpr (metricMatrix_posDef hp e hz).det_pos.ne')
  rw [Matrix.mul_neg, Matrix.trace_neg, ← metricTrace_apply hp _ e hz,
    ← Complex.ofReal_neg, ← metricMatrix_det_real hp e hz, ← Complex.ofReal_mul] at hd
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hd

/-- The logarithm of the Kähler volume relative to any fixed positive
volume evolves by minus the scalar curvature, even at the initial time. -/
theorem hasDerivWithinAt_kahlerLog (hw : IsKahlerRicciFlow w₀ w T) (Ω : PositiveVolume n X)
    (ht : t ∈ Ico 0 T) (hp : IsKahler (w t)) (x : X) :
    HasDerivWithinAt (fun s ↦ kahlerLog (w s) Ω x) (-scalarCurvature (w t) hp x) (Ico 0 T) t := by
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ x⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hd := (hw.hasDerivWithinAt_det_re ht hp e hz).log (metricMatrix_det_pos hp e hz).ne'
  rw [mul_div_cancel_left₀ _ (metricMatrix_det_pos hp e hz).ne', e.val.left_inv hx] at hd
  have h := (hd.const_add (Real.log (n.factorial : ℝ))).sub_const
    (Real.log (Ω.density e (e.val x)))
  apply h.congr_of_eventuallyEq_of_mem _ ht
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' := hw.2.2.choose s hs
  have he := kahlerLog_chart hs' Ω e hz
  have hpos := metricMatrix_det_pos hs' e hz
  rw [e.val.left_inv hx, Real.log_div (mul_pos (factorial_pos_real n) hpos).ne'
    (Ω.positive e _ hz).ne', Real.log_mul (factorial_pos_real n).ne' hpos.ne'] at he
  exact he

theorem hasDerivAt_kahlerLog (hw : IsKahlerRicciFlow w₀ w T) (Ω : PositiveVolume n X)
    (ht : t ∈ Ioo 0 T) (hp : IsKahler (w t)) (x : X) :
    HasDerivAt (fun s ↦ kahlerLog (w s) Ω x) (-scalarCurvature (w t) hp x) t :=
  (hw.hasDerivWithinAt_kahlerLog Ω ⟨ht.1.le, ht.2⟩ hp x).hasDerivAt (Ico_mem_nhds ht.1 ht.2)

/-- Heat equation of the logarithmic ratio with the initial right derivative. -/
theorem kahlerLog_heat_within (hw : IsKahlerRicciFlow w₀ w T) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (ht : t ∈ Ico 0 T) (hp : IsKahler (w t)) (x : X) :
    derivWithin (fun s ↦ kahlerLog (w s) Ω x) (Ico 0 T) t -
      complexLaplacian hp (volumeLogRatio (kahlerVolume (w t) hp) Ω) x =
      metricTrace hp χ x := by
  rw [(hw.hasDerivWithinAt_kahlerLog Ω ht hp x).derivWithin (uniqueDiffOn_Ico 0 T t ht)]
  exact neg_scalar_sub_laplacian_log hp Ω hχ x

/-- The heat equation of the logarithmic ratio at every interior time. -/
theorem kahlerLog_heat (hw : IsKahlerRicciFlow w₀ w T) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (ht : t ∈ Ioo 0 T) (hp : IsKahler (w t)) (x : X) :
    deriv (fun s ↦ kahlerLog (w s) Ω x) t -
      complexLaplacian hp (volumeLogRatio (kahlerVolume (w t) hp) Ω) x =
      metricTrace hp χ x := by
  rw [(hw.hasDerivAt_kahlerLog Ω ht hp x).deriv]
  exact neg_scalar_sub_laplacian_log hp Ω hχ x

end IsKahlerRicciFlow

end KAWA
