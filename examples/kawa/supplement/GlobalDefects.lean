module

public import FiniteCutoffs
public import DefectTransfer
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.Linarith

/-!
# A finite family of local solutions with small global errors

For the KAWA linearization, choose all chart weights before the error
tolerance. For any tolerance, one common positive time works for all
forcing terms. Each cutoff heat response is the weighted source plus an
element of the global forcing space. The equality is on the short slab,
while the residuals and their norm bounds are on the full unit slab.
-/

public section
noncomputable section
namespace KAWA
open Set Filter Cutoff LeanGeometry
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal Matrix.Norms.Elementwise Topology Manifold ContDiff Classical

set_option maxHeartbeats 3000000

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {S : ℝ} {w : ℝ → ↥(closedForms n X)} {s : Finset X}
  {K : X → Set (Fin n → ℂ)} {e : X → Chart n X} {α : ℝ≥0}

local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "G" => (chartForcing s e K (α : ℝ))

/-- The local heat operator applied after multiplying by the cutoff.
Off the chart we assign zero. Within the chart we evaluate the actual
derivatives, including at the boundary of the support. -/
@[expose] def cutoffHeatValue (L : EU ≃L[ℝ] V) (w : ℝ → ↥(closedForms n X))
    (a : Chart n X) (χ : EU → ℝ) (u : ℝ → EU → ℝ) (x : X) (t : ℝ) : ℝ :=
  let y := L.symm (a.val x)
  let A := complexHeatMatrix L (metricMatrix (w t) a (L y))
  if x ∈ a.val.source then
    deriv (fun z ↦ χ y * u z y) t -
      matrixLap A (fderiv ℝ (fderiv ℝ (χ * u t)) y)
  else 0

private theorem cutoffHeatValue_apply (L : EU ≃L[ℝ] V) (a : Chart n X)
    (χ : EU → ℝ) (u : ℝ → EU → ℝ) {y : EU} (hy : L y ∈ a.val.target) (t : ℝ) :
    cutoffHeatValue L w a χ u (a.val.symm (L y)) t =
      deriv (fun z ↦ χ y * u z y) t -
        matrixLap (complexHeatMatrix L (metricMatrix (w t) a (L y)))
          (fderiv ℝ (fderiv ℝ (χ * u t)) y) := by
  simp only [cutoffHeatValue, ite_eq_left (a.val.map_target hy),
    a.val.right_inv hy, L.symm_apply_apply]

private theorem cutoffHeatValue_zero (L : EU ≃L[ℝ] V) (a : Chart n X)
    {χ : EU → ℝ} {ρ : X → ℝ}
    (hχ : ∀ y, L y ∈ a.val.target → χ y = ρ (a.val.symm (L y)))
    (u : ℝ → EU → ℝ) {x : X} (hx : x ∉ tsupport ρ) (t : ℝ) :
    cutoffHeatValue L w a χ u x t = 0 := by
  by_cases h : x ∈ a.val.source
  · let y := L.symm (a.val x)
    have hy : L y ∈ a.val.target := by
      rw [show L y = a.val x from L.apply_symm_apply _]
      exact a.val.map_source h
    have hx' : a.val.symm (L y) = x := by
      rw [show L y = a.val x from L.apply_symm_apply _, a.val.left_inv h]
    have he : χ =ᶠ[𝓝 y] 0 := by
      have ht := L.continuous.continuousAt (x := y)
      have ha := (a.val.continuousOn_symm.continuousAt (a.val.open_target.mem_nhds hy)).comp ht
      have hv : ∀ᶠ z in 𝓝 (a.val.symm (L y)), ρ z = 0 := by
        rw [hx']
        exact notMem_tsupport_iff_eventuallyEq.mp hx
      filter_upwards [ht.eventually (a.val.open_target.eventually_mem hy),
        ha.eventually hv] with z hz hz'
      exact (hχ z hz).trans hz'
    have hm : χ * u t =ᶠ[𝓝 y] 0 := by
      filter_upwards [he] with z hz
      change χ z = 0 at hz
      simp [hz]
    have hh := (hm.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
    rw [← hx', cutoffHeatValue_apply L a χ u hy t, hh]
    simp [he.eq_of_nhds,matrixLap]
  · simp only [cutoffHeatValue,ite_eq_right h]

private theorem budget {I : Type*} [Fintype I] (C : I → ℝ) (hC : ∀ j, 0 < C j)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ≥0, 0 < ε ∧ (ε : ℝ) ≤ η ∧ ∑ j, C j * (ε : ℝ) < min η 1 := by
  let B := ∑ j, C j
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ (hC j).le
  have h : 0 < min η 1 / (B + 1) := div_pos (lt_min hη zero_lt_one) (by positivity)
  refine ⟨⟨_,h.le⟩,h,?_,?_⟩
  · exact (div_le_self (lt_min hη zero_lt_one).le
      (le_add_of_nonneg_left hB)).trans (min_le_left _ _)
  rw [← Finset.sum_mul]
  change B * (min η 1 / (B + 1)) < min η 1
  exact (mul_lt_mul_of_pos_right (lt_add_one B) h).trans_eq
    (mul_div_cancel₀ _ (by positivity))

variable [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

private theorem single_defect (L : EU ≃L[ℝ] V) (a : Chart n X) (c : EU) (r : ℝ≥0)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (ha : 0 < α) (hl : α < 1)
    (hm : MapsTo L (Metric.closedBall c (r : ℝ)) a.val.target)
    {ρ : X → ℝ} (hs : ∀ x ∈ tsupport ρ, x ∈ a.val.source ∧
      L.symm (a.val x) ∈ Metric.ball c (r : ℝ))
    {χ : EU → ℝ} (hχ : ∀ y, L y ∈ a.val.target → χ y = ρ (a.val.symm (L y))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T ε : ℝ≥0) (f : ↥G) (u : ℝ → EU → ℝ),
      let A := fun t y ↦ complexHeatMatrix L (metricMatrix (w t) a (L y))
      let g := fun p : ParabolicPoint EU ↦ f.val.1
        (a.val.symm (L p.space),projIcc 0 1 zero_le_one p.time)
      Controlled α (ε * ‖f‖₊) (cylinder c r T) (fun p ↦
        χ p.space * g p - (deriv (fun z ↦ χ p.space * u z p.space) p.time -
        matrixLap (A p.time p.space) (fderiv ℝ (fderiv ℝ (χ * u p.time)) p.space))) →
      ∃ d : ↥G, ‖d‖ ≤ (C * (ε : ℝ)) * ‖f‖ ∧
        (∀ x ∉ tsupport ρ, ∀ t : ↥J, d.val.1 (x,t) = 0) ∧
        ∀ x, ∀ t : ↥J, t.val ≤ T →
          cutoffHeatValue L w a χ u x t.val = ρ x * f.val.1 (x,t) + d.val.1 (x,t) := by
  obtain ⟨C,hC,H⟩ := exists_chartForcing_of_controlled_support L c r s hK ha hl.le a
    (isClosed_tsupport ρ).isCompact hs
  refine ⟨C,hC,?_⟩
  intro T ε f u A g h
  let F := fun p : X × ℝ ↦ ρ p.1 * f.val.1 (p.1,projIcc 0 1 zero_le_one p.2) -
    cutoffHeatValue L w a χ u p.1 p.2
  have hz (x : X) (hx : x ∉ tsupport ρ) (t : ℝ) : F (x,t) = 0 := by
    have hr : ρ x = 0 := by_contra fun h ↦ hx (subset_tsupport ρ h)
    simp only [F,hr,zero_mul,cutoffHeatValue_zero L a hχ u hx t,sub_zero]
  have he (p : ParabolicPoint EU) (hp : p ∈ cylinder c r T) :
      F (a.val.symm (L p.space),p.time) =
        χ p.space * g p - (deriv (fun z ↦ χ p.space * u z p.space) p.time -
        matrixLap (A p.time p.space) (fderiv ℝ (fderiv ℝ (χ * u p.time)) p.space)) := by
    dsimp only [F,A,g]
    rw [cutoffHeatValue_apply L a χ u (hm hp.2),hχ p.space (hm hp.2)]
  have hF : Controlled α (ε * ‖f‖₊) (cylinder c r T)
      (fun p ↦ F (a.val.symm (L p.space),p.time)) := by
    refine ⟨fun p hp ↦ (congrArg norm (he p hp)).trans_le (h.1 p hp),?_⟩
    rw [show ((cylinder c r T).domRestrict fun p ↦ F (a.val.symm (L p.space),p.time)) =
        ((cylinder c r T).domRestrict fun p ↦
          χ p.space * g p - (deriv (fun z ↦ χ p.space * u z p.space) p.time -
          matrixLap (A p.time p.space) (fderiv ℝ (fderiv ℝ (χ * u p.time)) p.space))) from
        funext fun p ↦ he p.val p.property]
    exact h.2
  obtain ⟨d,hd,hd'⟩ := H T (ε * ‖f‖₊) F (fun x hx t _ ↦ hz x hx t) hF
  refine ⟨-d,?_,?_,?_⟩
  · rw [norm_neg,mul_assoc]
    simpa only [NNReal.coe_mul,coe_nnNorm] using hd
  · intro x hx t
    change -(d.val.1 (x,t)) = 0
    rw [hd',hz x hx,neg_zero]
  intro x t ht
  change _ = _ + -(d.val.1 (x,t))
  rw [hd',projIcc_of_mem T.coe_nonneg (show t.val ∈ Icc (0 : ℝ) T from ⟨t.property.1,ht⟩)]
  simp only [F,projIcc_of_mem zero_le_one t.property,← sub_eq_add_neg,sub_sub_cancel]

variable [DecidableEq ι] [Nonempty ι]

/-- With a single fixed finite partition, every global forcing has
simultaneous local heat solutions. Their individual cutoff errors extend
to global Hölder forcing terms. The sum of relative error constants is
less than one and less than the prescribed tolerance. The partition and
the common gauge constant precede the tolerance, while the chosen short
time precedes the forcing and works on all shorter slabs. -/
theorem exists_global_chart_defects (L : EU ≃L[ℝ] V)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hw : SmoothMetricFamily w S) (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (ha : 0 < α) (hl : α < 1) :
    ∃ (i : X → ↥s) (c : X → EU) (b r : X → ℝ≥0),
      (∀ x, x ∈ (e (i x)).val.source ∧ (e (i x)).val x ∈ interior (K (i x)) ∧
        L (c x) = (e (i x)).val x ∧ 0 < r x ∧ r x < b x ∧ b x ≤ 1 ∧
        L '' Metric.closedBall (c x) (b x : ℝ) ⊆ K (i x)) ∧
    ∃ (q : Finset X) (ρ : ↥q → X → ℝ) (χ : ↥q → EU → ℝ),
      (∀ j, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (ρ j)) ∧ (∀ j x, 0 ≤ ρ j x) ∧
      (∀ x, ∑ j, ρ j x = 1) ∧
      (∀ j x, x ∈ tsupport (ρ j) → x ∈ (e (i j)).val.source ∧
        L.symm ((e (i j)).val x) ∈ Metric.ball (c j) (r j : ℝ)) ∧
      (∀ j, ContDiff ℝ ∞ (χ j) ∧ tsupport (χ j) ⊆ Metric.ball (c j) (r j : ℝ) ∧
        (∀ y, L y ∈ (e (i j)).val.target → χ j y = ρ j ((e (i j)).val.symm (L y))) ∧
        (∀ y, L y ∉ (e (i j)).val.target → χ j y = 0)) ∧
      ∃ H : ℝ≥0, ∀ η : ℝ, 0 < η →
      ∃ (ε : ℝ≥0) (R : ↥q → ℝ), 0 < ε ∧ (ε : ℝ) ≤ η ∧
        (∀ j, 0 ≤ R j) ∧ (∑ j, R j) < η ∧ (∑ j, R j) < 1 ∧
      ∃ τ : ℝ≥0, 0 < τ ∧ τ ≤ 1 ∧
        (∀ j : ↥q, τ ≤ b j ^ 2) ∧
        ∀ t ≤ τ, ∀ f : ↥(chartForcing s e K (α : ℝ)),
          ∃ (u : ↥q → ℝ → EU → ℝ) (d : ↥q → ↥G), ∀ j : ↥q,
            let A := fun z y ↦ complexHeatMatrix L (metricMatrix (w z) (e (i j)) (L y))
            let g := fun p : ParabolicPoint EU ↦ f.val.1
              ((e (i j)).val.symm (L p.space), projIcc 0 1 zero_le_one p.time)
            u j 0 = 0 ∧ IsParabolicC2On (cylinder (c j) (b j) t) (u j) ∧
            (∀ p ∈ cylinder (c j) (b j) t, HasDerivAt (fun z ↦ u j z p.space)
              (matrixLap (A p.time p.space) (fderiv ℝ (fderiv ℝ (u j p.time)) p.space)
                + g p) p.time) ∧
            eParabolicC2HolderGaugeOn α (cylinder (c j) (b j) t) (u j) ≤ ↑(H * ‖f‖₊) ∧
            Controlled α (ε * ‖f‖₊) (cylinder (c j) (r j) t) (lower (u j)) ∧
            ‖d j‖ ≤ R j * ‖f‖ ∧
            (∀ x ∉ tsupport (ρ j), ∀ v : ↥J, (d j).val.1 (x,v) = 0) ∧
            ∀ x, ∀ v : ↥J, v.val ≤ t →
              cutoffHeatValue L w (e (i j)) (χ j) (u j) x v.val =
                ρ j x * f.val.1 (x,v) + (d j).val.1 (x,v) := by
  obtain ⟨i,c,b,r,hball,q,ρ,χ,hρ,hn,hsum,hs,hχ,H,hctrl⟩ :=
    exists_finite_chart_cutoff_control L hc (fun x ↦ (hK x).2) hw hS hp ha hl
  have hm (j : ↥q) : MapsTo L (Metric.closedBall (c j) (r j : ℝ)) (e (i j)).val.target := by
    obtain ⟨_,_,_,_,hr,_,hb⟩ := hball j
    have hle : (r j : ℝ) ≤ b j := by exact_mod_cast hr.le
    exact mapsTo_iff_image_subset.mpr
      (((image_mono (Metric.closedBall_subset_closedBall hle)).trans hb).trans (hK _).2)
  choose C hC hdef using fun j : ↥q ↦ single_defect (w := w) (s := s)
    L (e (i j)) (c j) (r j) hK ha hl (hm j) (hs j) (hχ j).2.2.1
  refine ⟨i,c,b,r,hball,q,ρ,χ,hρ,hn,hsum,hs,hχ,H,?_⟩
  intro η hη
  obtain ⟨ε,hε,hsmall,hR⟩ := budget C hC hη
  obtain ⟨τ,hτ,h1,hb,hsolve⟩ := hctrl ε hε
  refine ⟨ε,fun j ↦ C j * (ε : ℝ),hε,hsmall,
    fun j ↦ mul_nonneg (hC j).le ε.coe_nonneg,hR.trans_le (min_le_left _ _),
    hR.trans_le (min_le_right _ _),τ,hτ,h1,hb,?_⟩
  intro t ht f
  obtain ⟨u,hu⟩ := hsolve t ht f
  choose d hd hz he using fun j : ↥q ↦ hdef j t ε f (u j) (hu j).2.2.2.2.2
  refine ⟨u,d,?_⟩
  intro j A g
  obtain ⟨h0,hreg,hpde,hg,hlow,_⟩ := hu j
  exact ⟨h0,hreg,hpde,hg,hlow,hd j,hz j,he j⟩

end KAWA
