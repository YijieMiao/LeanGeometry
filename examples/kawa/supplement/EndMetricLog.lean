module

public import LeanGeometry.KahlerRicciFlow.TerminalMetric

/-! # Convergence of the log volume density at a finite terminal time -/

public section
namespace KAWA
open Filter Set
open scoped ContDiff Manifold Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b χ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- The scalar evolution law has the expected terminal right hand side in
KAWA §3.4 as soon as the spatial Hessians converge and the limit is positive. -/
theorem terminal_kahlerLog_limit (hw : IsKahlerRicciFlow b w T) (hT : 0 < T)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) (f : FunR)
    (hl : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Tendsto (fun t ↦ iteratedFDeriv ℝ 2
        (flowPotential hw.1 hw.2.2.choose Ω t ∘ e.val.symm) z)
        (𝓝[<] T) (𝓝 (iteratedFDeriv ℝ 2 (f ∘ e.val.symm) z)))
    (hp : IsKahler (b + T • χ + ddC n X f)) (x : X) :
    Tendsto (fun t ↦ kahlerLog (w t) Ω x) (𝓝[<] T)
      (𝓝 (kahlerLog (b + T • χ + ddC n X f) Ω x)) := by
  let e := achart V x
  let z := e.val x
  let a := b + T • χ + ddC n X f
  have hz : z ∈ e.val.target := e.val.map_source (mem_chart_source V x)
  have h := terminal_form_limit hw hT Ω hχ f hl e z hz
  have hm : Tendsto (fun t ↦ metricMatrix (w t) e z) (𝓝[<] T) (𝓝 (metricMatrix a e z)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have he (v : V) : Tendsto (fun t ↦ ((w t).val e z ![Pi.single i 1,v] / 2 : ℝ))
        (𝓝[<] T) (𝓝 (a.val e z ![Pi.single i 1,v] / 2)) :=
      (((ContinuousAlternatingMap.apply ℝ V ℝ ![Pi.single i 1,v]).continuous.tendsto _).comp h).div_const 2
    exact ((Complex.continuous_ofReal.tendsto _).comp (he (Complex.I • Pi.single j 1))).add
      (((Complex.continuous_ofReal.tendsto _).comp (he (Pi.single j 1))).mul_const Complex.I)
  have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.det.re) :=
    Complex.continuous_re.comp continuous_id.matrix_det
  have hdet := (hc.tendsto _).comp hm
  exact ((hdet.const_mul (n.factorial : ℝ)).div_const (Ω.density e z)).log
    (div_pos (mul_pos (factorial_pos_real n) (metricMatrix_det_pos hp e hz))
      (Ω.positive e _ hz)).ne'

end KAWA
