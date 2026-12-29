module

public import SectionWeightedTransfer

/-! # Counterexample to the p. 34 Hessian estimate with the Ricci representative

The form β is precisely the p. 33 representative of the limiting class.
The null locus uses the cohomologous semipositive representative α computed
in Example 4.2. The same solution satisfies (4.1) and the conclusion of
Proposition 4.15 for every positive exponent.
-/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter IsManifold Matrix
open scoped ContDiff Manifold Topology ENNReal ComplexOrder MatrixOrder
local notation "V" => (Fin 2 → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ,V), Surface; 𝓘(ℝ,ℝ), ℝ⟯
variable {p q : ↥(closedForms 2 Surface)} {s ν : ℝ}
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
open MeasureTheory
private local instance : MeasurableSpace Surface := borel Surface

theorem weighted_ricci_obstruction (hp : IsKahler p) (hc : classOf 2 Surface p = (4 : ℝ) • a - b) :
    let T := 1 / (2 * Real.pi)
    let s := (4 * Real.pi)⁻¹
    let α := (2*s) • ambientForm
    let β := p - T • ricciForm p hp
    let B := fun t : ℝ ↦ T⁻¹ • ((T - t) • p + t • β)
    let Ω := kahlerVolume p hp
    let U := (surfaceNullLocus α)ᶜ
    0 < T ∧ flowTime p = ENNReal.ofReal T ∧ classOf 2 Surface β = a ∧
    topPowerIntegral hp β = 1 ∧ IsNefAndBig hp (classOf 2 Surface β) ∧
    classOf 2 Surface α = classOf 2 Surface β ∧ surfaceNullLocus α = range exceptional ∧
    ∃ (u : FunR) (ε : ℝ) (w : ℝ → ↥(closedForms 2 Surface)),
      α = β + ddC 2 Surface u ∧ (∀ x, u x ≤ 0) ∧ 0 < ε ∧
      IsForwardMaximal p w (ENNReal.ofReal T) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hp w t) ∧
      let ψ := fun x ↦ poleLog s x + (u x : WithBot ℝ)
      UpperSemicontinuous ψ ∧ (∀ x, ψ x ≤ 0) ∧
      (∀ x, ψ x = ⊥ ↔ x ∈ surfaceNullLocus α) ∧
      (∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
        ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x) ∧
      (∀ Θ : PositiveVolume 2 Surface,
        Integrable (fun x ↦ (ψ x).unbotD 0) (positiveVolumeMeasure hp Θ) ∧
        ∀ᵐ x ∂positiveVolumeMeasure hp Θ, ψ x ≠ ⊥) ∧
      (∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∈ U →
        ε • metricMatrix p e z ≤ metricMatrix β e z +
          leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z)) ∧
      (∃ φ : ℝ → FunR, SmoothScalarFamily (n := 2) (fun y : Surface × ℝ ↦ φ y.2 y.1) T ∧
        φ 0 = 0 ∧
        (∀ t ∈ Ico 0 T, w t = B t + ddC 2 Surface (φ t) ∧ IsKahler (B t + ddC 2 Surface (φ t)) ∧
          ∀ x : Surface, HasDerivWithinAt (fun r ↦ φ r x)
            (kahlerLog (B t + ddC 2 Surface (φ t)) Ω x) (Ico 0 T) t) ∧
        ∀ ν : ℝ, 0 < ν → ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ x ∈ U,
          ν * (ψ x).unbotD 0 - C ≤ φ t x) ∧
      ∀ ν : ℝ, 2 ≤ ν →
        (∃ ρ : FunR, IsKahler (β + ddC 2 Surface ρ + (ν * ε) • p)) ∧
        ∀ ρ : FunR,
          let f := fun y ↦ ν * (ψ y).unbotD 0 + (1 - ν) * ρ y
          (¬ ∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∈ U →
            (ν^2 * ε) • metricMatrix p e z ≤ metricMatrix β e z +
              leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z)) ∧
          ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (T - δ) (T + δ),
            ∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∈ U →
              (ν^2 * ε / 2) • metricMatrix p e z ≤ metricMatrix (B t) e z +
                leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z) := by
  intro T s α β B Ω U
  obtain ⟨hT,ht,hβ,_,hsq,hbig,_,w,hw,_,hvol,_⟩ := example_4_2_flow p hp hc
  obtain ⟨_,hs,_,ha,_,_,hn,_⟩ := weighted_example_4_2 hp hc
  have hclass : classOf 2 Surface α = classOf 2 Surface β := ha.trans hβ.symm
  have hnef : IsNefAndBig hp (classOf 2 Surface β) := hβ.symm ▸ hbig
  have hU : U = (range exceptional)ᶜ := congrArg (fun A : Set Surface ↦ Aᶜ) hn
  obtain ⟨u,he,hu⟩ := nonpositive_change hclass
  obtain ⟨ε,hε,hbar⟩ := exceptional_barrier p hs
  obtain ⟨husc,hneg,hbot,hreg,hint,_⟩ := shifted_pole_properties hp hs u hu
  refine ⟨hT,ht,hβ,hsq,hnef,hclass,hn,u,ε,w,he,hu,hε,hw,hvol,?_⟩
  intro ψ
  have hU' (x : Surface) : x ∈ U ↔ ψ x ≠ ⊥ := by
    rw [hU]
    exact (not_congr (hbot x)).symm
  have hb (e : Chart 2 Surface) (z : V) (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ U) :
      ε • metricMatrix p e z ≤ metricMatrix β e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z) := by
    rw [hU] at hx
    have hchange := shifted_weighted_levi hs u he 1 0 e z hz hx
    simp only [one_mul,sub_self,zero_mul,add_zero] at hchange
    exact (hbar e z hz ((poleWeight_pos_iff hs _).mpr hx)).trans_eq hchange.symm
  refine ⟨husc,hneg,fun x ↦ (hbot x).trans (by rw [show surfaceNullLocus α = _ from hn]),
    hreg,hint,hb,?_,?_⟩
  · let χ := T⁻¹ • (β - p)
    have hΩ : ricciVolume Ω = -χ := (corrected_background hp hT).1
    have hB : B = fun t ↦ p + t • χ :=
      funext fun t ↦ ((corrected_background hp hT).2 t).1
    have hT' : β = p + T • χ := by
      unfold χ
      rw [smul_inv_smul₀ hT.ne',add_sub_cancel]
    obtain ⟨φ,hf,hi,hsol⟩ := (finite_flow_iff_affine_scalar hT Ω hΩ).mp (hw.2.1 _ hT le_rfl)
    rw [hB]
    refine ⟨φ,hf,hi,hsol,?_⟩
    intro ν hν
    rw [hT'] at hb
    obtain ⟨C,hC,hl⟩ := scalar_singular_potential hT hp Ω hΩ ψ husc hreg hε
      (fun e z hz hx ↦ hb e z hz ((hU' _).mpr hx)) ν hν
    refine ⟨C,hC,?_⟩
    intro t ht' x hx
    apply hl φ hf hi (fun r hr ↦ (hsol r hr).2) t ht' x
    obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp ((hU' x).mp hx)
    rw [← hr,WithBot.unbotD_coe]
  intro ν hν
  have hν' : 0 < ν := zero_lt_two.trans_le hν
  refine ⟨(nef_iff 2 Surface p β hp).mp hnef.1 _ (mul_pos hν' hε),?_⟩
  intro ρ f
  have hfail (d : ℝ) (hd : 0 < d) :
      ¬ ∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∈ U →
        d • metricMatrix p e z ≤ metricMatrix β e z +
          leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z) := by
    intro h
    apply weighted_pole_obstruction hp hs hν (ρ-u) hd
    intro e z hz hx
    exact (h e z hz (by rw [hU]; exact hx)).trans_eq
      (shifted_weighted_levi hs u he ν ρ e z hz hx)
  have hd := mul_pos (sq_pos_of_pos hν') hε
  refine ⟨hfail _ hd,?_⟩
  rintro ⟨δ,hδ,h⟩
  have h0 := h T ⟨sub_le_self T hδ.le,le_add_of_nonneg_right hδ.le⟩
  have hBT : B T = β := by
    unfold B
    rw [sub_self,zero_smul,zero_add,inv_smul_smul₀ hT.ne']
  rw [hBT] at h0
  exact hfail _ (half_pos hd) h0

end KAWA.Ruled
