module

public import RNull
public import RSelf
public import SectionCollapse
import LeanGeometry.Geometry.Kahler.VolumeRigidity
import LeanGeometry.Geometry.Complex.AnalyticOperations

/-! # KAWA §4.2 and the finite-time collapse branch

Collapse needs neither a resolution of a singular variety nor a current.
The limit along a given variety uses the same modification for every time
and for the endpoint. Its volume is the integral over its regular part.
-/

public section
noncomputable section
namespace KAWA.CT
open Function Filter Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ComplexOrder MatrixOrder ENNReal
set_option maxHeartbeats 2600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ,Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "Q" => (Fin n → ℂ)

/-- Zero total intersection puts every point in the null locus.
Dimension zero is excluded by positivity, even for a signed representative. -/
theorem integralNull_of_zero [PreconnectedSpace X] (hp : IsKahler p)
    (hz : topPowerIntegral hp α = 0) : integralNull α = univ := by
  apply eq_univ_of_forall
  intro x
  let _ : Nonempty X := ⟨x⟩
  have hn : 0 < n := by
    by_contra! h
    have he : n = 0 := Nat.eq_zero_of_le_zero h
    subst n
    have hpos := topPowerIntegral_pos_of_mem (a := p) hp ⟨p,hp,rfl⟩
    have heq : topPowerIntegral hp p = topPowerIntegral hp α := by
      simp only [topPowerIntegral,relativeDet,Matrix.det_isEmpty]
    exact hpos.ne' (heq.trans hz)
  refine ⟨n,univ,hn,irreducible_univ,?_,mem_univ _,(regularIntegral_self hp α).trans hz⟩
  rw [regularPart_univ]
  exact ⟨x,mem_univ _⟩

/-- The intrinsic null locus and the singularity set both fill X. -/
theorem collapsed_integralNull [PreconnectedSpace X] (hp : IsKahler p)
    (hw : IsForwardMaximal p w (ENNReal.ofReal T))
    (hn : ¬ ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hp w t)
    (hα : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp) :
    singularitySet w T = integralNull α ∧ integralNull α = univ ∧
      IsAnalyticSubvariety Q (singularitySet w T) := by
  obtain ⟨_,_,hz,_,he⟩ := collapsed_finite_time hp hw hn
  have hnul := integralNull_of_zero hp (hz α hα)
  exact ⟨he.trans hnul.symm,hnul,he.symm ▸ IsAnalyticSubvariety.univ⟩

theorem tendsto_regularIntegral (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T)
    (ht : 0 < T) (hα : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp)
    {m : ℕ} {V : Set X} (R : KahlerModification (n := n) m V) :
    Tendsto (fun t ↦ regularIntegral m V (w t)) (𝓝[<] T) (𝓝 (regularIntegral m V α)) := by
  let := R.top
  let := R.charts
  let := R.man
  let := R.haus
  let := R.compact
  let := R.connected
  simp_rw [integral_on_resolution R.positive _ R.regular]
  exact tendsto_pullback_volume_endpoint hp hw ht R.positive R.f hα

/-- The last formulation on p. 28 with the regular-part integral. -/
theorem mem_integralNull_iff_vanishing (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T)
    (ht : 0 < T) (hα : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp)
    (hr : HasModifications n X) (x : X) :
    x ∈ integralNull α ↔ ∃ (m : ℕ) (V : Set X), 0 < m ∧
      IsIrreducibleAnalyticSubvariety Q V ∧ (regularPart (n := n) m V).Nonempty ∧ x ∈ V ∧
      Tendsto (fun t ↦ regularIntegral m V (w t)) (𝓝[<] T) (𝓝 0) := by
  constructor
  · rintro ⟨m,V,hm,hV,hR,hx,hz⟩
    obtain ⟨R⟩ := hr m V hm hV hR
    exact ⟨m,V,hm,hV,hR,hx,hz ▸ tendsto_regularIntegral hp hw ht hα R⟩
  rintro ⟨m,V,hm,hV,hR,hx,hz⟩
  obtain ⟨R⟩ := hr m V hm hV hR
  exact ⟨m,V,hm,hV,hR,hx,tendsto_nhds_unique (tendsto_regularIntegral hp hw ht hα R) hz⟩

end KAWA.CT
