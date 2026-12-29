module

public import ECompact
public import LeanGeometry.KahlerRicciFlow.HeatChart
import LeanGeometry.Geometry.Kahler.Pluriharmonic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Ring

/-! # Continuation on the unit interval and addition of a logarithmic correction -/

public section
noncomputable section
namespace KAWA.Elliptic
open KAWA.Yau Set Filter
open scoped Topology Manifold ContDiff ComplexOrder
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

/-- A relatively closed property propagates through the whole interval
when it holds at zero and persists under small additive shifts. -/
theorem forall_Icc_of_closed_of_eventually (P : ℝ → Prop) (h₀ : P 0)
    (hc : IsClosed {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ P s})
    (ho : ∀ s ∈ Icc (0 : ℝ) 1, P s → ∀ᶠ r : ℝ in 𝓝 0, P (s + r)) :
    ∀ s ∈ Icc (0 : ℝ) 1, P s := by
  let J := Icc (0 : ℝ) 1
  let S := {s : ↥J | P s.val}
  have hc' : IsClosed S := by
    have hS : S = (Subtype.val : ↥J → ℝ) ⁻¹' {s : ℝ | s ∈ J ∧ P s} :=
      Set.ext fun s ↦ ⟨fun h ↦ ⟨s.property,h⟩, fun h ↦ h.2⟩
    rw [hS]
    exact hc.preimage continuous_subtype_val
  have ho' : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    have ht : Tendsto (fun t : ↥J ↦ t.val - s.val) (𝓝 s) (𝓝 0) := by
      have hsub : Continuous (fun t : ↥J ↦ t.val - s.val) :=
        continuous_subtype_val.sub continuous_const
      simpa only [sub_self] using hsub.tendsto s
    filter_upwards [ht.eventually (ho _ s.property hs)] with t h
    rw [add_sub_cancel] at h
    exact h
  let : ConnectedSpace ↥J := Subtype.connectedSpace
    ⟨nonempty_Icc.mpr zero_le_one, isPreconnected_Icc⟩
  have hu : S = univ := IsClopen.eq_univ ⟨hc',ho'⟩
    ⟨⟨0,left_mem_Icc.mpr zero_le_one⟩,h₀⟩
  intro s hs
  show (⟨s,hs⟩ : ↥J) ∈ S
  rw [hu]
  exact mem_univ _

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- A smooth correction at a solved parameter adds to the potential.
Subtracting its new base value leaves the form unchanged. The logarithmic
constant rescales the density multiplier by precisely the exponential of
its negative. -/
theorem add_log_correction (hp : IsKahler p) (F : FunR) (x₀ : X)
    {s k : ℝ} (u : FunR) (hq : IsKahler (p + ddC n X u))
    (he : ∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x))
    (r c : ℝ) (v : FunR)
    (hv : ∀ j : Chart n X, ∀ z ∈ j.val.target,
      (metricMatrix (p + ddC n X u) j z + chartLevi v j z).PosDef ∧
      Real.log ((metricMatrix (p + ddC n X u) j z + chartLevi v j z).det.re /
        (metricMatrix (p + ddC n X u) j z).det.re) = r * F (j.val.symm z) - c) :
    ∃ w : FunR, w x₀ = 0 ∧ IsKahler (p + ddC n X w) ∧
      ∀ x, relativeDet hp (p + ddC n X w) x =
        k * Real.exp (-c) * Real.exp ((s + r) * F x) := by
  let q := p + ddC n X u
  let d : FunR := ContMDiffMap.const ((u + v) x₀)
  have hw : p + ddC n X (u + v - d) = q + ddC n X v := by
    rw [map_sub, ddC_zero_of_locally_constant d (fun _ ↦ Eventually.of_forall fun _ ↦ rfl),
      sub_zero, map_add, ← add_assoc]
  refine ⟨u + v - d, sub_self _, ?_⟩
  rw [hw]
  have hpos : IsKahler (q + ddC n X v) := by
    intro j z hz
    apply (positive_iff_posDef (metricMatrix_isHermitian _ j hz) (metricMatrix_eval _ j hz)).mpr
    rw [metricMatrix_add, metricMatrix_ddC v j hz]
    exact (hv j z hz).1
  refine ⟨hpos, fun x ↦ ?_⟩
  let j := achart V x
  have hx : x ∈ j.val.source := mem_chart_source _ _
  have hz := j.val.map_source hx
  have hlog : Real.log (relativeDet hq (q + ddC n X v) x) = r * F x - c := by
    have h := (hv j _ hz).2
    rw [j.val.left_inv hx] at h
    rw [relativeDet_chart hq _ j hx, metricMatrix_add, metricMatrix_ddC v j hz]
    exact h
  have hdet : relativeDet hp (q + ddC n X v) x =
      relativeDet hp q x * relativeDet hq (q + ddC n X v) x := by
    rw [relativeDet_chart hp _ j hx, relativeDet_chart hp q j hx, relativeDet_chart hq _ j hx,
      mul_comm, div_mul_div_cancel₀ (metricMatrix_det_pos hq j hz).ne']
  have he' : relativeDet hp q x = k * Real.exp (s * F x) := he x
  rw [hdet, he', ← Real.exp_log (Mass.det_pos hq hpos x), hlog, sub_eq_add_neg, Real.exp_add,
    add_mul, Real.exp_add]
  ring

end KAWA.Elliptic
