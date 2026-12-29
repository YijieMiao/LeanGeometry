module

public import GlobalHeat
public import SmoothRatio
public import LeanGeometry.KahlerRicciFlow.HeatPerturbation
public import LeanGeometry.KahlerRicciFlow.HeatLift
import all LeanGeometry.KahlerRicciFlow.HeatPerturbation
import all LeanGeometry.KahlerRicciFlow.MetricLinearization
import all LeanGeometry.KahlerRicciFlow.HeatFreezing

/-!
# The smooth Monge–Ampère residual near the trial metric
-/
public section
noncomputable section
namespace KAWA
open Set Filter LeanGeometry
open scoped ComplexOrder Matrix.Norms.Elementwise NNReal Topology Manifold ContDiff

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 3000000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
  {α S : ℝ} {w : ℝ → ↥(closedForms n X)}
local notation "J" => (Icc (0 : ℝ) 1)
local notation "V" => (Fin n → ℂ)
local notation "G" => (chartForcing s e K α)
local notation "D" => (potentialDomain s e K U α)
local notation "P" => ChartPoints s K
local notation "π" => (chartPoint (s := s) (K := K) e)

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "T" => (potentialTime (s := s) (e := e) (K := K) (U := U) (α := α))

/-- The nonlinear residual is smooth on one neighborhood of zero, with
time-dependent linear heat derivative. -/
theorem SmoothMetricFamily.exists_smooth_heat_residual
    (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < α) (hl : α < 1) :
    let A := fun q : P ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2
    ∃ (F : ↥D → ↥G) (L : ↥D ≃L[ℝ] ↥G),
      F 0 = 0 ∧ HasStrictFDerivAt F (L : ↥D →L[ℝ] ↥G) 0 ∧
      (∀ u (p : P), (L u).val.1 (π p) = chartHeat A u p) ∧
      ∀ᶠ u in 𝓝 (0 : ↥D), ContDiffAt ℝ ∞ F u ∧ ∀ p : P, (A p + chartLevi (fun x ↦ potentialValue u (x,p.2.val.1)) (e p.1) p.2.val.2).PosDef ∧
        (F u).val.1 (π p) = (T u).val.1 (π p) - Real.log ((A p + chartLevi (fun x ↦ potentialValue u (x,p.2.val.1)) (e p.1) p.2.val.2).det.re / (A p).det.re) := by
  intro A
  have ho := fun i ↦ (hU i).1
  have hk := fun i ↦ (hU i).2.1
  have : CompleteSpace ↥D := potentialDomain_complete hc ha ho hk
  have hLift := exists_potentialLevi (s := s) (e := e) (K := K) (U := U) (α := α) ho hk
  unfold HasLeviLift at hLift
  refine hLift.elim fun B' hB' ↦ ?_
  have hB := hB'.1
  have hb := hB'.2
  have hs := potentialValue_contDiffAt (s := s) (e := e) (K := K) (U := U) (α := α) hc ho hk
  have hpos := hw.eventually_posDef_add (s := s) (α := α) hS hp hK B' hb (by
    intro p u
    rw [hB]
    exact isHermitian_leviMatrix (hs u _ p.2.property.1 _ _ ((hK p.1).2 p.2.property.2)))
  refine (hw.exists_strict_residual (s := s) (K := K) (e := e) (α := α) (E := ↥D) (Z := ℝ) hS hp hK hc ha hl B' hb
    (levi_lift_change (s := s) (E := ↥D) (e := e) (K := K) hK (potentialValue (α := α) (U := U) (s := s) (e := e) (K := K)) hs B' hB) 0 T (0 : ↥D →L[ℝ] ℝ)).elim fun R hR' ↦ hR'.elim fun Q hQ' ↦ ?_
  have hR := hQ'.1
  have hQ := hQ'.2.1
  have hq := hQ'.2.2.1
  have he := hQ'.2.2.2
  let F : ↥D → ↥G := fun u ↦ (R u).1
  let L : ↥D →L[ℝ] ↥G := (ContinuousLinearMap.fst ℝ ↥G ℝ).comp Q
  have hL (u : ↥D) (p : P) : (L u).val.1 (π p) = chartHeat A u p := by
    have h := (hq u).2 p
    exact h.trans (congrArg (fun Z : M ↦ (T u).val.1 (π p) - ((A p)⁻¹ * Z).trace.re) (hB p u))

  have hπ : Function.Surjective (chartPoint (s := s) (K := K) e) := by
    rintro ⟨x,t⟩
    obtain ⟨i,hi,hx,hz⟩ := hc x
    exact ⟨⟨⟨i,hi⟩,⟨(t,(e i).val x),t.property,interior_subset hz⟩⟩,
      Prod.ext ((e i).val.left_inv hx) rfl⟩
  refine (hw.exists_global_heat_bounds hS hp hU hK hc ha hl).elim fun _ hsol' ↦ ?_
  have hsol := hsol'.2.2.2.1
  have eq (u : ↥D) (f : ↥G) : L u = f ↔ ∀ p, chartHeat A u p = f.val.1 (π p) := by
    constructor
    · exact fun h p ↦ (hL u p).symm.trans (congrArg (fun v : ↥G ↦ v.val.1 (π p)) h)
    · intro h
      exact holderGraph.ext (fun x ↦ (hπ x).elim fun p he ↦
        (congrArg (fun y ↦ (L u).val.1 y) he.symm).trans (((hL u p).trans (h p)).trans
          (congrArg (fun y ↦ f.val.1 y) he)))
  have hin : L.ker = ⊥ := LinearMap.ker_eq_bot'.mpr fun u h ↦
    (hsol 0).unique ((eq u 0).mp h) ((eq 0 0).mp (map_zero L))
  have hon : L.range = ⊤ := LinearMap.range_eq_top.mpr fun f ↦
    (hsol f).exists.elim fun u hu ↦ ⟨u,(eq u f).mpr hu⟩
  let I := ContinuousLinearEquiv.ofBijective L hin hon
  have hF : HasStrictFDerivAt F (I : ↥D →L[ℝ] ↥G) 0 := by
    change HasStrictFDerivAt F L 0
    exact hQ.fst
  refine ⟨F,I,congrArg Prod.fst hR,hF,hL,?_⟩
  have hentries (i j : Fin n) : ∃ u v : ↥(chartPieces s K α), ∀ p : P,
      u.val.1 p = (A p i j).re ∧ v.val.1 p = (A p i j).im := by
    let J' : M →L[ℝ] ℂ := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin n ↦ ℂ) j).comp (ContinuousLinearMap.proj i)
    obtain ⟨u,hu⟩ := entries (s := s) hw hS hK ha hl (Complex.reCLM.comp J')
    obtain ⟨v,hv⟩ := entries (s := s) hw hS hK ha hl (Complex.imCLM.comp J')
    exact ⟨u,v,fun p ↦ ⟨hu p,hv p⟩⟩
  refine (det_bound (s := s) hw hS hp hK).elim fun c hh' ↦ ?_
  have hc' := hh'.1
  have hd := hh'.2
  have hlog : ∀ᶠ v in 𝓝 (0 : ↥D), ∀ p : P,
      (F v).val.1 (π p) = (T v).val.1 (π p) -
        Real.log ((A p + B' p v).det.re / (A p).det.re) := by
    filter_upwards [he] with v hv p
    exact (hv.2 p).2.trans (zero_add _)
  filter_upwards [eventually_eventually_nhds.mpr hlog, hpos] with u hu hpu
  refine ⟨?_,fun p ↦ ?_⟩
  · let Y := fun y ↦ T y - F y
    have hy : ContDiffAt ℝ ∞ Y u := by
      refine smooth_log_at_variation hπ A B' hc' hd hentries hb Y u hpu ?_
      filter_upwards [hu] with y hy p
      change (T y).val.1 (π p) - (F y).val.1 (π p) = _
      exact (congrArg ((T y).val.1 (π p) - ·) (hy p)).trans (sub_sub_cancel _ _)
    have eh : F = fun y ↦ T y - Y y := funext fun y ↦ (sub_sub_cancel _ _).symm
    have ht : ContDiffAt ℝ ∞ (fun v ↦ T v) u := (T).contDiff.contDiffAt
    exact (ht.sub hy).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq eh)
  · have hh (Z : M) (hz : B' p u = Z) : (A p + Z).PosDef ∧
        (F u).val.1 (π p) = (T u).val.1 (π p) - Real.log ((A p + Z).det.re / (A p).det.re) := by
      subst Z
      exact ⟨hpu p,hu.self_of_nhds p⟩
    exact hh _ (hB p u)

end KAWA
