module

public import LeanWorkspace.KAWA.FlowEvolution
import LeanWorkspace.KAWA.MongeAmpere
import LeanWorkspace.KAWA.FormOpen
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Initial time derivatives and pointwise linearization in KAWA §3.3

The formulas here concern smooth spatial slices. Pointwise directional
derivatives do not imply Fréchet differentiability between the parabolic
Hölder spaces of (3.9).
-/

public section

namespace KAWA

open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ}

local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

namespace IsKahlerRicciFlow

/-- The second derivative of the normalized potential, up to time zero. -/
theorem flowPotential_second (hw : IsKahlerRicciFlow w₀ w T) (Ω : PositiveVolume n X)
    (ht : t ∈ Ico 0 T) (hp : IsKahler (w t)) (x : X) :
    HasDerivWithinAt
      (fun r ↦ derivWithin (fun s ↦ flowPotential hw.1 hw.2.2.choose Ω s x) (Ico 0 T) r)
      (-scalarCurvature (w t) hp x) (Ico 0 T) t := by
  apply (hw.hasDerivWithinAt_kahlerLog Ω ht hp x).congr_of_eventuallyEq_of_mem _ ht
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (flowPotential_deriv hw.1 hw.2.2.choose Ω hs x).derivWithin (uniqueDiffOn_Ico 0 T s hs)

/-- The three explicit coefficients F₀, F₁ and F₂ on page 15. -/
theorem flowPotential_initial_jet (hw : IsKahlerRicciFlow w₀ w T) (Ω : PositiveVolume n X)
    (hT : 0 < T) (h₀ : IsKahler w₀) (x : X) :
    let φ := fun s ↦ flowPotential hw.1 hw.2.2.choose Ω s x
    φ 0 = 0 ∧ derivWithin φ (Ico 0 T) 0 = volumeLogRatio (kahlerVolume w₀ h₀) Ω x ∧
      derivWithin (derivWithin φ (Ico 0 T)) (Ico 0 T) 0 = -scalarCurvature w₀ h₀ x := by
  have h0 : 0 ∈ Ico (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hu := uniqueDiffOn_Ico 0 T 0 h0
  have h := hw.2.1
  subst w₀
  refine ⟨?_, ?_, (hw.flowPotential_second Ω h0 h₀ x).derivWithin hu⟩
  · exact congrArg (fun u : FunR ↦ u x) (flowPotential_zero hw.1 hw.2.2.choose Ω hT)
  · rw [(flowPotential_deriv hw.1 hw.2.2.choose Ω h0 x).derivWithin hu, kahlerLog_eq h₀ Ω]

end IsKahlerRicciFlow

/-- Real directional variations stay in the Kähler locus near zero. -/
theorem eventually_kahler_variation (hp : IsKahler b) (a : ↥(closedForms n X)) :
    ∀ᶠ r : ℝ in 𝓝 0, IsKahler (b + r • a) := by
  let := moduleTopology ℝ ↥(closedForms n X)
  let : ContinuousAdd ↥(closedForms n X) := IsModuleTopology.toContinuousAdd ℝ _
  have hc : Continuous (fun r : ℝ ↦ b + r • a) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact hc.continuousAt.eventually ((isOpen_IsKahler n X).eventually_mem
    (show b + (0 : ℝ) • a ∈ {w | IsKahler w} from by simpa using hp))

/-- The first variation in an arbitrary direction of closed real (1,1)-forms.
By `eventually_kahler_variation` the volume is geometric on an open
interval about zero. -/
theorem kahlerLog_variation (hp : IsKahler b) (a : ↥(closedForms n X))
    (Ω : PositiveVolume n X) (x : X) :
    HasDerivAt (fun r : ℝ ↦ kahlerLog (b + r • a) Ω x) (metricTrace hp a x) 0 := by
  let e : Chart n X := ⟨chartAt (Fin n → ℂ) x, chart_mem_atlas _ x⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  let A := metricMatrix b e (e.val x)
  let B := metricMatrix a e (e.val x)
  have hd : HasDerivAt (fun r : ℝ ↦ A + r • B) B 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const B).const_add A
  have hi : IsUnit (A + (0 : ℝ) • B).det := by
    rw [zero_smul, add_zero]
    exact isUnit_iff_ne_zero.mpr (metricMatrix_posDef hp e hz).det_pos.ne'
  have he := (hasDerivWithinAt_det (hd.hasDerivWithinAt (s := univ)) hi).hasDerivAt univ_mem
  have htrace : (metricTrace hp a x : ℂ) = (A⁻¹ * B).trace := by
    have h := metricTrace_apply hp a e hz
    rw [e.val.left_inv hx] at h
    exact h
  have hdet : (A.det.re : ℂ) = A.det := metricMatrix_det_real hp e hz
  rw [zero_smul, add_zero, ← htrace, ← hdet, ← Complex.ofReal_mul] at he
  have hr : HasDerivAt (fun r : ℝ ↦ (A + r • B).det.re)
      (A.det.re * metricTrace hp a x) 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) he
  have h1 := factorial_pos_real n
  have h2 : 0 < A.det.re := metricMatrix_det_pos hp e hz
  have h3 := Ω.positive e _ hz
  have h := ((hr.const_mul (n.factorial : ℝ)).div_const (Ω.density e (e.val x))).log
    (show (n.factorial : ℝ) * (A + (0 : ℝ) • B).det.re / Ω.density e (e.val x) ≠ 0 from by
      rw [zero_smul, add_zero]
      exact (div_pos (mul_pos h1 h2) h3).ne')
  rw [zero_smul, add_zero, div_div_div_cancel_right₀ h3.ne',
    mul_div_mul_left _ _ h1.ne', mul_div_cancel_left₀ _ h2.ne'] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_kahler_variation hp a] with r hr'
  have h' := kahlerLog_chart hr' Ω e hz
  rw [e.val.left_inv hx, metricMatrix_add, metricMatrix_smul] at h'
  exact h'

/-- The linearization of the spatial operator in (3.9), evaluated pointwise
on smooth potentials at a fixed time. -/
theorem kahlerLog_potential_variation (ψ η : FunR) (hp : IsKahler (b + ddC n X ψ))
    (Ω : PositiveVolume n X) (x : X) :
    HasDerivAt (fun r : ℝ ↦ kahlerLog (b + ddC n X (ψ + r • η)) Ω x)
      (complexLaplacian hp η x) 0 := by
  apply (kahlerLog_variation hp (ddC n X η) Ω x).congr_of_eventuallyEq
  filter_upwards with r
  rw [map_add, map_smul, add_assoc]

/-- Both components of (3.9) as a directional derivative at a space-time
point. Time derivatives use the designated set, so the result also applies
at an included endpoint. -/
theorem parabolic_operator_variation (ψ η : ℝ → FunR) (hp : IsKahler (b + ddC n X (ψ t)))
    (Ω : PositiveVolume n X) (x : X) (S : Set ℝ)
    (hψ : DifferentiableWithinAt ℝ (fun s ↦ ψ s x) S t)
    (hη : DifferentiableWithinAt ℝ (fun s ↦ η s x) S t) :
    HasDerivAt (fun r : ℝ ↦
      (derivWithin (fun s ↦ (ψ s + r • η s) x) S t -
        kahlerLog (b + ddC n X (ψ t + r • η t)) Ω x, (ψ 0 + r • η 0) x))
      (derivWithin (fun s ↦ η s x) S t - complexLaplacian hp (η t) x, η 0 x) 0 := by
  have hlin (u v : ℝ) : HasDerivAt (fun r : ℝ ↦ u + r * v) v 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add u
  have h := ((hlin (derivWithin (fun s ↦ ψ s x) S t)
    (derivWithin (fun s ↦ η s x) S t)).sub (kahlerLog_potential_variation (ψ t) (η t) hp Ω x)).prodMk
      (hlin (ψ 0 x) (η 0 x))
  apply h.congr_of_eventuallyEq
  filter_upwards with r
  change (derivWithin ((fun s ↦ ψ s x) + (fun s ↦ r * η s x)) S t - _, ψ 0 x + r * η 0 x) = _
  rw [derivWithin_add hψ (hη.const_mul r), derivWithin_const_mul r hη]
  rfl

end KAWA
