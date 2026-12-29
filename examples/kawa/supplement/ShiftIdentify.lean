module

public import ShiftCompare
public import ShiftCoordinates
import all LeanGeometry.KahlerRicciFlow.DomainRealization

/-!
# Identification of the scalar solution under a localized translation

At a point of the original ball the shifted equation supplies the
inverse pullback of both spatial derivatives. Off the cutoff support the
ordinary equation suffices because the homeomorphism is locally the
identity. Comparison identifies the values without a continuity
assumption on the pullback in the full Hölder norm.
-/

public section
namespace KAWA.LocalShift
open Set Filter Matrix
open scoped ContDiff Topology NNReal ComplexOrder Matrix.Norms.Elementwise
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000

variable {n : ℕ} {ι : Type*} [Fintype ι]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [T2Space X] [CompactSpace X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {α : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "J" => (Icc (0 : ℝ) 1)
local notation "D" => (potentialDomain s e K U α)
local notation "P" => ChartPoints s K

omit [T2Space X] in
private theorem compare_over_charts (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hK : ∀ j, K j ⊆ (e j).val.target)
    (u : ↥D) (A : P → M) (Y : X × ↥J → ℝ)
    (hu : ∀ p : P,
      let H := chartLevi (fun y ↦ potentialValue u (y,p.2.val.1)) (e p.1) p.2.val.2
      (A p).PosDef ∧ (A p + H).PosDef ∧
        u.val.2.1.val.1 (chartPoint e p) -
          Real.log ((A p + H).det.re / (A p).det.re) = Y (chartPoint e p))
    (v : ↥D) (G : X ≃ₜ X)
    (hv : ∀ t : ↥J, ∀ y, ∃ (j : ↥s) (z : V) (hz : z ∈ K j),
      let p : P := ⟨j,⟨(t.val,z),t.property,hz⟩⟩
      let w := fun b ↦ potentialValue v (G.symm b,t.val)
      let B := A p + chartLevi w (e j) z
      (e j).val.symm z = G y ∧ ContDiffAt ℝ 2 (w ∘ (e j).val.symm) z ∧ B.PosDef ∧
        v.val.2.1.val.1 (y,t) - Real.log (B.det.re / (A p).det.re) = Y (chartPoint e p))
    (x : X) {t : ℝ} (ht : t ∈ Ico 0 1) :
    potentialValue v (x,t) = potentialValue u (G x,t) := by
  refine potentialValue_eq_of_pullback ho hk u v G ?_ x ht
  intro t ht y
  let τ : ↥J := ⟨t,Ioo_subset_Icc_self ht⟩
  refine (hv τ (G.symm y)).elim fun j h ↦ h.elim fun z h ↦ h.elim fun hz H ↦ ?_
  let p : P := ⟨j,⟨(τ.val,z),τ.property,hz⟩⟩
  have he : (e j).val.symm z = y := H.1.trans (G.apply_symm_apply y)
  have he' : (e j).val y = z := (congrArg (e j).val he.symm).trans
    ((e j).val.right_inv (hK j hz))
  have hy : y ∈ (e j).val.source := he ▸ (e j).val.map_target (hK j hz)
  have hu' := hu p
  refine ⟨j,A p,?_⟩
  dsimp only
  rw [he']
  refine ⟨hy,hz,H.2.1,hu'.1,H.2.2.1,hu'.2.1,?_⟩
  refine H.2.2.2.trans (hu'.2.2.symm.trans ?_)
  exact congrArg (fun b ↦ u.val.2.1.val.1 (b,τ) -
    Real.log ((A p + chartLevi (fun q ↦ potentialValue u (q,t)) (e j) z).det.re /
      (A p).det.re)) he

/-- A local residual equation at the moved points and the ordinary
equation off the support force the desired center evaluation. The shift
neighborhood is chosen once for all candidate variations. -/
theorem eventually_center_eq (L : EU ≃L[ℝ] V)
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hK : ∀ j, K j ⊆ (e j).val.target)
    (hcov : ∀ y, ∃ i ∈ s, y ∈ (e i).val.source ∧ (e i).val y ∈ interior (K i))
    (i : ↥s) (x : EU) (r : ℝ≥0)
    (hm : MapsTo L (Metric.closedBall x (r : ℝ)) (K i))
    {χ : EU → ℝ} (hc : ContDiff ℝ ∞ χ) (hb : ∀ z, χ z ∈ J)
    (hs : tsupport χ ⊆ Metric.ball x (r : ℝ)) (hx : χ x = 1)
    (u : ↥D) (A : P → M) (Y : X × ↥J → ℝ)
    (hu : ∀ p : P,
      let H := chartLevi (fun y ↦ potentialValue u (y,p.2.val.1)) (e p.1) p.2.val.2
      (A p).PosDef ∧ (A p + H).PosDef ∧
        u.val.2.1.val.1 (chartPoint e p) -
          Real.log ((A p + H).det.re / (A p).det.re) = Y (chartPoint e p)) :
    ∀ᶠ a in 𝓝 (0 : EU), ∀ v : ↥D,
      (∀ z ∈ Metric.closedBall x (r : ℝ), ∀ t : ↥J, ∀ hz : L (shift χ a z) ∈ K i,
        let p : P := ⟨i,⟨(t.val,L (shift χ a z)),t.property,hz⟩⟩
        let w := (fun y ↦ potentialValue v (y,t.val)) ∘ (e i).val.symm ∘ L
        let B := A p + leviJet L (recover χ a z (fderiv ℝ w z,fderiv ℝ (fderiv ℝ w) z))
        B.PosDef ∧ v.val.2.1.val.1 ((e i).val.symm (L z),t) -
          Real.log (B.det.re / (A p).det.re) = Y (chartPoint e p)) →
      (∀ p : P, (chartPoint e p).1 ∉ ((e i).val.symm ∘ L) '' tsupport χ →
        let H := chartLevi (fun y ↦ potentialValue v (y,p.2.val.1)) (e p.1) p.2.val.2
        (A p + H).PosDef ∧ v.val.2.1.val.1 (chartPoint e p) -
          Real.log ((A p + H).det.re / (A p).det.re) = Y (chartPoint e p)) →
      ∀ t ∈ Ico (0 : ℝ) 1, potentialValue v ((e i).val.symm (L x),t) =
        potentialValue u ((e i).val.symm (L (x+a)),t) := by
  filter_upwards [eventually_coordinate_translation L ho hk i (hK i) x r hm hc hb hs]
    with a ha
  refine ha.elim fun G hG ↦ ?_
  intro v hin hout t ht
  have he : G ((e i).val.symm (L x)) = (e i).val.symm (L (x+a)) := by
    simpa only [shift,hx,one_smul] using (hG.2 x (Metric.mem_closedBall_self r.coe_nonneg)).2.1
  refine (compare_over_charts ho hk hK u A Y hu v G ?_ _ ht).trans
    (congrArg (fun y ↦ potentialValue u (y,t)) he)
  intro τ y
  by_cases hy : y ∈ ((e i).val.symm ∘ L) '' tsupport χ
  · refine hy.elim fun z h ↦ ?_
    have hz := Metric.ball_subset_closedBall (hs h.1)
    have hshift := hG.2 z hz
    have hz' := hm hshift.1
    have hjet := hshift.2.2 α v τ.val τ.property
    have hzy : (e i).val.symm (L z) = y := h.2
    subst y
    refine ⟨i,L (shift χ a z),hz',hshift.2.1.symm,hjet.1,?_⟩
    let f := fun q ↦ potentialValue v (q,τ.val)
    let w := f ∘ (e i).val.symm ∘ L
    have hlevi : chartLevi (fun q ↦ potentialValue v (G.symm q,τ.val)) (e i)
        (L (shift χ a z)) =
          leviJet L (recover χ a z (fderiv ℝ w z,fderiv ℝ (fderiv ℝ w) z)) := hjet.2
    rw [hlevi]
    exact hin z hz τ hz'
  · refine (hcov y).elim fun j h ↦ ?_
    let k : ↥s := ⟨j,h.1⟩
    let z := (e k).val y
    have hz : z ∈ K k := interior_subset h.2.2
    have hez : (e k).val.symm z = y := (e k).val.left_inv h.2.1
    let p : P := ⟨k,⟨(τ.val,z),τ.property,hz⟩⟩
    have hp : (chartPoint e p).1 = y := hez
    have houtside := hout p (fun h' ↦ hy (hp ▸ h'))
    have hId := hG.1 y hy
    have hG₀ : G y = y := hId.1.self_of_nhds
    let f := fun q ↦ potentialValue v (q,τ.val)
    have heq : f ∘ G.symm ∘ (e k).val.symm =ᶠ[𝓝 z] f ∘ (e k).val.symm := by
      have hcont := ((e k).val.continuousAt_symm (hK k hz)).tendsto
      rw [hez] at hcont
      filter_upwards [hcont.eventually hId.2] with q hq
      exact congrArg f hq
    have hv := (spatial_spec ho v k τ z (hk k hz)).1
    have hlevi : chartLevi (fun q ↦ potentialValue v (G.symm q,τ.val)) (e k) z =
        chartLevi f (e k) z := congrArg leviMatrix (heq.fderiv.fderiv_eq (𝕜 := ℝ))
    refine ⟨k,z,hz,hez.trans hG₀.symm,hv.congr_of_eventuallyEq heq,?_⟩
    rw [hlevi]
    refine ⟨houtside.1,?_⟩
    have htime : v.val.2.1.val.1 (y,τ) = v.val.2.1.val.1 (chartPoint e p) :=
      congrArg (fun q ↦ v.val.2.1.val.1 (q,τ)) hez.symm
    exact (congrArg (· - Real.log ((A p + chartLevi f (e k) z).det.re / (A p).det.re))
      htime).trans houtside.2

end KAWA.LocalShift
