module

public import SmoothBranch
public import ShiftDerivative
public import LeanGeometry.KahlerRicciFlow.HeatConstruction

/-!
# Applying residual smoothness to the actual Kähler–Ricci trial

The trial metric and residual are those calculated from the given
initial metric. For every exponent the short-time solution is selected
together with the relative linearization estimate. The remaining premise
in the recovery implication is the localized translation construction.
-/

public section
namespace KAWA
open Matrix Set Filter
open scoped Manifold Topology ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 2400000


set_option maxSynthPendingDepth 3
/-- A simultaneous trial and recovery theorem in every complex dimension. -/
theorem exists_shift_trial (g₀ : KahlerMetric n X) :
    ∃ (c : ℝ) (hc : 0 < c) (s : Finset X) (e : X → Chart n X) (K U : X → Set (Fin n → ℂ)),
      (∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
        IsCompact (closure (U i))) ∧
      (∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target) ∧
      (∀ y, ∃ i ∈ s, y ∈ (e i).val.source ∧ (e i).val y ∈ interior (K i)) ∧
      ∃ S : ℝ, 1 < S ∧ ∃ ψ : ℝ → FunR,
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) S ∧ ψ 0 = 0 ∧
        let g := fun t : ℝ ↦ c • g₀.val + t • (-ricciForm g₀.val g₀.property) + ddC n X (ψ t)
        let Ω := kahlerVolume (c • g₀.val) (g₀.property.smul hc)
        let H : X × ℝ → ℝ := fun p ↦ derivWithin (fun r ↦ ψ r p.1) (Ico 0 S) p.2 -
          kahlerLog (g p.2) Ω p.1
        (∀ t ∈ Ico 0 S, IsKahler (g t)) ∧ SmoothScalarFamily (n := n) H S ∧
        (∀ x, H (x,0) = 0) ∧
        ∀ α : ℝ, 0 < α → α < 1 →
          let A := fun p : ChartPoints s K ↦ metricMatrix (g p.2.val.1) (e p.1) p.2.val.2
          ∃ (F : ↥(potentialDomain s e K U α) → ↥(chartForcing s e K α))
            (L : ↥(potentialDomain s e K U α) ≃L[ℝ] ↥(chartForcing s e K α)),
            (∀ v (p : ChartPoints s K), (L v).val.1 (chartPoint e p) = chartHeat A v p) ∧
            ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ u : ↥(potentialDomain s e K U α),
            ContDiffAt ℝ ∞ F u ∧
            (∀ z, ‖L.symm (fderiv ℝ F u z) - z‖ ≤ (1/2 : ℝ) * ‖z‖) ∧
            (∀ᶠ v in 𝓝 u, ∀ p : ChartPoints s K,
              let Y := chartLevi (fun y ↦ potentialValue v (y,p.2.val.1)) (e p.1) p.2.val.2
              (A p + Y).PosDef ∧ (F v).val.1 (chartPoint e p) =
                v.val.2.1.val.1 (chartPoint e p) - Real.log ((A p + Y).det.re / (A p).det.re)) ∧
            (∀ p : X × ↥(Icc (0 : ℝ) 1), (F u).val.1 p =
              rightTimeShift ε (fun t ↦ H (p.1,t)) p.2 - H (p.1,p.2)) ∧
            ε < 1 ∧
            (∀ x, ψ 0 x + potentialValue u (x,0) = 0) ∧
            (∀ p : ChartPoints s K,
              let x := (chartPoint e p).1
              let t := p.2.val.1
              let Y := chartLevi (fun y ↦ potentialValue u (y,t)) (e p.1) p.2.val.2
              (A p + Y).PosDef ∧ (t ≤ ε →
                HasDerivWithinAt (fun r ↦ ψ r x + potentialValue u (x,r))
                  (kahlerLog (g t) Ω x + Real.log ((A p + Y).det.re / (A p).det.re))
                  (Icc 0 ε) t)) ∧
            ∀ T : ℝ, ∀ hT : 0 < T, T ≤ ε →
              (∀ i ∈ s, ∀ x ∈ interior (K i),
                ∃ (b : V → ↥(potentialDomain s e K U α)) (Φ : V × ↥(potentialDomain s e K U α) → ↥(chartForcing s e K α)), b 0 = u ∧
                  (fun w ↦ Φ (0,w)) =ᶠ[𝓝 u] F ∧ ContDiffAt ℝ ∞ Φ (0,u) ∧ ContinuousAt b 0 ∧
                  ∀ᶠ a in 𝓝 0, Φ (a,b a) = Φ (0,b 0) ∧ ∀ t : ↥(Icc (0 : ℝ) T),
                    potentialValue (b a) ((e i).val.symm x,t.val) =
                      potentialValue u ((e i).val.symm (x+a),t.val)) →
              ∃! w, SolvesKRF (mul_pos (inv_pos.mpr hc) hT) g₀ w := by
  refine (exists_scalar_of_linear_heat g₀.property).elim fun c h ↦
    h.elim fun hc h ↦ h.elim fun s h ↦ h.elim fun e h ↦ h.elim fun K h ↦ h.elim fun U h ↦
    h.elim fun hU h ↦ h.elim fun hK h ↦ h.elim fun hcov h ↦ h.elim fun S h ↦
    h.elim fun hS h ↦ h.elim fun ψ h ↦ h.elim fun hψ h ↦ h.elim fun hinit h ↦
    h.elim fun hg h ↦ h.elim fun hH h ↦ h.elim fun h0 _ ↦
      ⟨c,hc,s,e,K,U,hU,hK,hcov,S,hS,ψ,hψ,hinit,hg,hH,h0,?_⟩
  intro α hα hl A
  let g := fun t : ℝ ↦ c • g₀.val + t • (-ricciForm g₀.val g₀.property) + ddC n X (ψ t)
  let Ω := kahlerVolume (c • g₀.val) (g₀.property.smul hc)
  have hw := smoothMetricFamily_of_potential (c • g₀.val) (-ricciForm g₀.val g₀.property) hψ
  refine (hw.exists_regular_branch hS (fun t ht ↦ hg t ⟨ht.1,ht.2.trans_lt hS⟩)
    hU hK hcov hα hl hH h0).elim fun F h ↦ h.elim fun L hL ↦ ⟨F,L,hL.1,?_⟩
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [hL.2,hsmall] with ε hε he
  refine hε.elim fun u hu ↦ ?_
  have hz (x : X) : ψ 0 x + potentialValue u (x,0) = 0 := by
    have h : potentialValue u (x,0) = 0 := (u.property.1 x).1
    simp [hinit,h]
  have hd (p : ChartPoints s K) :
      let x := (chartPoint e p).1
      let t := p.2.val.1
      let Y := chartLevi (fun y ↦ potentialValue u (y,t)) (e p.1) p.2.val.2
      (A p + Y).PosDef ∧ (t ≤ ε →
        HasDerivWithinAt (fun r ↦ ψ r x + potentialValue u (x,r))
          (kahlerLog (g t) Ω x + Real.log ((A p + Y).det.re / (A p).det.re))
          (Icc 0 ε) t) := by
    intro x t Y
    refine ⟨(hu.2.2.1.self_of_nhds p).1,fun ht ↦ ?_⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := p.2.property.1
    have sub : Icc 0 ε ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right he.le
    have sub' : Icc (0 : ℝ) 1 ⊆ Ico 0 S := fun _ hr ↦ ⟨hr.1, hr.2.trans_lt hS⟩
    have hψ' : HasDerivWithinAt (fun r ↦ ψ r x)
        (derivWithin (fun r ↦ ψ r x) (Ico 0 S) t) (Ico 0 S) t :=
      ((hψ.contDiffOn_time x).differentiableOn (by simp) t (sub' ht')).hasDerivWithinAt
    have hd := (hψ'.mono (sub.trans sub')).add (((u.property.1 x).2 ⟨t,ht'⟩).mono sub)
    have eq := hu.2.2.2.2 p ht
    change derivWithin (fun r ↦ ψ r x) (Ico 0 S) t - kahlerLog (g t) Ω x +
      u.val.2.1.val.1 (x,⟨t,ht'⟩) = Real.log ((A p + Y).det.re / (A p).det.re) at eq
    have alg (a b d r : ℝ) (hx : a - b + d = r) : a + d = b + r := by
      rw [← hx]; abel
    exact (alg _ _ _ _ eq) ▸ hd
  refine ⟨u,hu.1,hu.2.1,hu.2.2.1,hu.2.2.2.1,he,hz,hd,?_⟩
  intro T hT hle hshift
  have hsp := potential_spatial_jets_of_residual_shifts (T := T)
    hcov hα (fun i ↦ (hU i).1) (fun i ↦ (hU i).2.1) L F u hu.1 hu.2.1 hshift
  have hf := smoothScalarFamily_of_trial_spatial_jets hT hle he.le hS hK hcov
    (c • g₀.val) (-ricciForm g₀.val g₀.property) Ω hψ (potentialValue u) hg hH hd hsp
  exact solvesKRF_of_trial_variation g₀ hc hT hle he.le hK hcov ψ (potentialValue u)
    hf hz (fun t ht ↦ hg t ⟨ht.1, ht.2.trans (hle.trans_lt (he.trans hS))⟩) hd

end KAWA
