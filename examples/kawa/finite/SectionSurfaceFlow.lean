module

public import SectionRayBarrier
public import SectionRegularLimit
public import SectionExceptionalLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! # Noncollapsed finite time singularities on the one-point blowup -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter Blowup
open scoped ContDiff Manifold Topology ENNReal
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


/-- Derive the pullback ray and the vanishing period directly from
maximality and noncollapse for an arbitrary initial metric. -/
theorem noncollapsed_endpoint_ray {p : ↥(closedForms 2 Surface)} {T : ℝ}
    {w : ℝ → ↥(closedForms 2 Surface)} (hp : IsKahler p)
    (hw : IsForwardMaximal p w (ENNReal.ofReal T))
    (hn : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hp w t) :
    (∃ r : ℝ, 0 < r ∧ classOf 2 Surface p -
      (2 * Real.pi * T) • firstChernClass p hp = r • a) ∧
    Tendsto (fun t ↦ period false (w t)) (𝓝[<] T) (𝓝 0) := by
  let x := period true p
  let y := -period false p
  have hc : classOf 2 Surface p = x • a + y • b := class_periods p
  obtain ⟨ht,he,_⟩ := finite_endpoint hp hw
  have hT : T = time x y :=
    (ENNReal.ofReal_eq_ofReal_iff ht.le (time_pos ((cone x y).mp ⟨p,hp,hc⟩)).le).mp
      (he.symm.trans (lifespan hp hc))
  have hxy : -3*y < x := by
    by_contra! h
    obtain ⟨hα,_,_,_,hv,_⟩ := noncollapse_at_finite_time hp hw
    rw [hT,(terminal_class hp hc).1 h] at hα
    let r := (-x-3*y)/2
    have hrep : classOf 2 Surface (p - T • ricciForm p hp) = r • a + (-r) • b := by
      rw [hT,hα,smul_sub,neg_smul,sub_eq_add_neg]
    have hpos := hv.mp hn
    rw [square hp hrep,neg_sq,sub_self] at hpos
    exact hpos.false
  refine ⟨⟨x+3*y,by linarith,by rw [hT]; exact (terminal_class hp hc).2 hxy.le⟩,?_⟩
  have hc' : Continuous (fun t : ℝ ↦ -(y + 2 * Real.pi * t)) := by fun_prop
  have hz : -(y + 2 * Real.pi * T) = 0 := by
    rw [hT,time_eq_right hxy.le,mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero),
      add_neg_cancel,neg_zero]
  have hlim : Tendsto (fun t : ℝ ↦ -(y + 2 * Real.pi * t)) (𝓝[<] T) (𝓝 0) := by
    simpa only [hz] using (hc'.tendsto T).mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with t h h'
  have c := (hw.2.1.class_eq hp (le_of_lt h')
    ((ENNReal.ofReal_lt_ofReal_iff ht).mpr h)).trans (ray hp hc t)
  exact (periods c).1.symm

/-- The conclusions of Theorems 4.3–4.5 on this surface. The representative
used to integrate on the regular loci is the normalized plane pullback at
the scale determined by the initial periods. -/
theorem noncollapsed_surface_flow {p : ↥(closedForms 2 Surface)} {T : ℝ}
    {w : ℝ → ↥(closedForms 2 Surface)} (hp : IsKahler p)
    (hw : IsForwardMaximal p w (ENNReal.ofReal T))
    (hn : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hp w t) :
    letI := moduleTopology ℝ (H11 2 Surface)
    ∃ r : ℝ, 0 < r ∧
      let q := r • ambientForm
      classOf 2 Surface q = classOf 2 Surface (p - T • ricciForm p hp) ∧
      Tendsto (fun t ↦ classOf 2 Surface (w t)) (𝓝[<] T) (𝓝 (classOf 2 Surface q)) ∧
      IsNefAndBig hp (classOf 2 Surface q) ∧
      (∃ g : ↥(closedForms 2 offExceptional), OpenDomain.IsKahler g ∧
        SmoothTerminalOn offExceptional w T g) ∧
      singularitySet w T = surfaceNullLocus q ∧ surfaceNullLocus q = range exceptional ∧
      IsIrreducibleAnalyticSubvariety (Fin 2 → ℂ) (singularitySet w T) := by
  let := moduleTopology ℝ (H11 2 Surface)
  obtain ⟨⟨d,hd,ha⟩,hz⟩ := noncollapsed_endpoint_ray hp hw hn
  let r := d * (2 * Real.pi)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have he : classOf 2 Surface (r • ambientForm) =
      classOf 2 Surface p - (2 * Real.pi * T) • firstChernClass p hp := by
    rw [ha,a,smul_smul,map_smul]
  have ht := (finite_endpoint hp hw).1
  have hf := hw.2.1 T ht le_rfl
  obtain ⟨hnul,ψ,hψ,_,_,hE,hs,ε,hε,hbar⟩ := ray_barrier hp hr
  obtain ⟨hsub,hlim⟩ := smooth_limit_of_poles hp hf ht he ψ hψ hs hε
    (fun e z h h' ↦ hbar e z h (mt (hE _).mpr h'))
  have heq : singularitySet w T = surfaceNullLocus (r • ambientForm) := by
    refine Subset.antisymm (fun x hx ↦ (hE x).mp (hsub hx)) ?_
    rw [hnul]
    exact section_subset_singularitySet_of_period_zero hp ht hf false hz
  refine ⟨r,hr,he.trans (finite_representative_class hp T).symm,
    (finite_class_limit_iff hp hw).mpr he.symm,?_,hlim offExceptional ?_,heq,hnul,?_⟩
  · rw [he]
    exact (noncollapse_at_finite_time hp hw).2.2.2.2.2.1.mp hn
  · intro x hx h
    exact hx (hnul ▸ (hE x).mp h)
  · rw [heq,hnul]
    exact exceptional_irreducible

end KAWA.Ruled
