module

public import MetricCutoff
import LeanGeometry.KahlerRicciFlow.AtlasPartition

/-!
# Finite localization on the actual Kähler manifold

For the linear heat problem of KAWA §3.3 choose a finite refinement of the
given cover by smaller balls, then take a subordinate smooth partition of
unity. Each partition weight gives a smooth Euclidean cutoff by extension
by zero. A single positive time works for every patch and every forcing.
-/

public section
namespace KAWA
open Set Filter LeanGeometry Cutoff
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal Matrix.Norms.Elementwise Topology Manifold ContDiff

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {S : ℝ} {w : ℝ → ↥(closedForms n X)} {s : Finset X}
  {K : X → Set (Fin n → ℂ)} {e : X → Chart n X} {α : ℝ≥0}
local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)

omit [T2Space X] in
private theorem cutoff_from_weight (L : EU ≃L[ℝ] V) (a : Chart n X)
    {x₀ : EU} {r : ℝ≥0} {ρ : X → ℝ}
    (hρ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ ρ)
    (hs : ∀ x ∈ tsupport ρ, x ∈ a.val.source ∧
      L.symm (a.val x) ∈ Metric.ball x₀ (r : ℝ)) :
    ∃ χ : EU → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Metric.ball x₀ (r : ℝ) ∧
      (∀ y, L y ∈ a.val.target → χ y = ρ (a.val.symm (L y))) ∧
      (∀ y, L y ∉ a.val.target → χ y = 0) := by
  classical
  let χ := fun y : EU ↦ if L y ∈ a.val.target then ρ (a.val.symm (L y)) else 0
  have he (y : EU) (hy : L y ∈ a.val.target) : χ y = ρ (a.val.symm (L y)) :=
    ite_eq_left hy
  have hz (y : EU) (hy : L y ∉ a.val.target) : χ y = 0 := ite_eq_right hy
  let F := L.symm ∘ a.val
  have hc : IsCompact (F '' tsupport ρ) :=
    (isClosed_tsupport ρ).isCompact.image_of_continuousOn
      (L.symm.continuous.comp_continuousOn (a.val.continuousOn.mono
        (fun x hx ↦ (hs x hx).1)))
  have hsub : tsupport χ ⊆ F '' tsupport ρ := by
    refine closure_minimal ?_ hc.isClosed
    intro y hy
    have hy' : χ y ≠ 0 := hy
    have hm : L y ∈ a.val.target := by_contra fun h ↦ hy' (hz y h)
    rw [he y hm] at hy'
    refine ⟨a.val.symm (L y), subset_tsupport ρ hy', ?_⟩
    simp only [F, Function.comp_apply, a.val.right_inv hm, L.symm_apply_apply]
  refine ⟨χ, contDiff_iff_contDiffAt.mpr ?_, hsub.trans (image_subset_iff.mpr
    (fun x hx ↦ (hs x hx).2)), he, hz⟩
  intro y
  by_cases hy : L y ∈ a.val.target
  · have hd := smooth_in_chart ⟨ρ, hρ⟩ a hy
    apply (hd.comp (f := L) y L.contDiff.contDiffAt).congr_of_eventuallyEq
    exact (L.continuous.continuousAt.eventually (a.val.open_target.eventually_mem hy)).mono he
  · have h : y ∉ tsupport χ := by
      intro h
      obtain ⟨x, hx, rfl⟩ := hsub h
      apply hy
      simp only [F, Function.comp_apply, L.apply_symm_apply]
      exact a.val.map_source (hs x hx).1
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h)

private theorem partition_in_real_balls (L : EU ≃L[ℝ] V)
    (i : X → ↥s) (c : X → EU) (r : X → ℝ≥0)
    (hr : ∀ x, 0 < r x)
    (hx : ∀ x, x ∈ (e (i x)).val.source)
    (hc : ∀ x, L.symm ((e (i x)).val x) = c x) :
    ∃ (q : Finset X) (ρ : ↥q → X → ℝ) (χ : ↥q → EU → ℝ),
      (∀ j, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (ρ j)) ∧ (∀ j x, 0 ≤ ρ j x) ∧
      (∀ x, ∑ j, ρ j x = 1) ∧
      (∀ j x, x ∈ tsupport (ρ j) → x ∈ (e (i j)).val.source ∧
        L.symm ((e (i j)).val x) ∈ Metric.ball (c j) (r j : ℝ)) ∧
      (∀ j, ContDiff ℝ ∞ (χ j) ∧ tsupport (χ j) ⊆ Metric.ball (c j) (r j : ℝ) ∧
        (∀ y, L y ∈ (e (i j)).val.target → χ j y = ρ j ((e (i j)).val.symm (L y))) ∧
        (∀ y, L y ∉ (e (i j)).val.target → χ j y = 0)) := by
  let a (x : X) := e (i x)
  let W (x : X) := L.symm ⁻¹' Metric.ball (c x) (r x : ℝ)
  have ho (x) : IsOpen (W x) := Metric.isOpen_ball.preimage L.symm.continuous
  let U (x : X) := (a x).val.source ∩ (a x).val ⁻¹' W x
  have hU (x : X) : IsOpen (U x) := (a x).val.isOpen_inter_preimage (ho x)
  have hcover : univ ⊆ ⋃ x, U x := by
    intro x _
    refine mem_iUnion.mpr ⟨x, hx x, ?_⟩
    change L.symm ((e (i x)).val x) ∈ Metric.ball (c x) (r x : ℝ)
    rw [hc]
    exact Metric.mem_ball_self (hr x)
  obtain ⟨q, hq⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  have h : ∀ y, ∃ x ∈ q, y ∈ (a x).val.source ∧ (a x).val y ∈ interior (W x) := by
    intro y
    obtain ⟨x, hxy, hsrc, hw⟩ := mem_iUnion₂.mp (hq (mem_univ y))
    exact ⟨x, hxy, hsrc, (ho x).interior_eq.symm ▸ (show (a x).val y ∈ W x from hw)⟩
  obtain ⟨ρ, hρ, hn, hsum, hs⟩ := exists_chart_partition h
  have hloc (j : ↥q) (x : X) (hy : x ∈ tsupport (ρ j)) :
      x ∈ (e (i j)).val.source ∧
        L.symm ((e (i j)).val x) ∈ Metric.ball (c j) (r j : ℝ) :=
    ⟨(hs j x hy).1, show (a j).val x ∈ W j from interior_subset (hs j x hy).2⟩
  choose χ hχ using fun j : ↥q ↦ cutoff_from_weight L (e (i j)) (hρ j) (hloc j)
  exact ⟨q, ρ, χ, hρ, hn, hsum, hloc, hχ⟩

private theorem simultaneous_time {I : Type*} [Finite I] (δ : I → ℝ≥0)
    (hδ : ∀ i, 0 < δ i) :
    ∃ τ : ℝ≥0, 0 < τ ∧ τ ≤ 1 ∧ ∀ i, τ ≤ δ i := by
  have h : ∀ᶠ τ in 𝓝[>] (0 : ℝ≥0), ∀ i, τ < δ i :=
    eventually_all.mpr fun i ↦ (eventually_lt_nhds (hδ i)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ τ in 𝓝[>] (0 : ℝ≥0), 0 < τ := self_mem_nhdsWithin
  have hlt : ∀ᶠ τ in 𝓝[>] (0 : ℝ≥0), τ < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨τ, hτ, h1, hh⟩ := (hpos.and (hlt.and h)).exists
  exact ⟨τ, hτ, h1.le, fun i ↦ (hh i).le⟩

variable [DecidableEq ι] [Nonempty ι]

set_option maxHeartbeats 2600000 in
/-- A finite refinement of the given Kähler charts with smooth weights
and simultaneous local heat solutions. The same partition, cylinders,
and gauge constant work for all tolerances. For a fixed tolerance the
time is uniform over the whole cover and the entire forcing space. -/
theorem exists_finite_chart_cutoff_control (L : EU ≃L[ℝ] V)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hk : ∀ i, K i ⊆ (e i).val.target)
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
      ∃ H : ℝ≥0, ∀ ε : ℝ≥0, 0 < ε → ∃ τ : ℝ≥0, 0 < τ ∧ τ ≤ 1 ∧
        (∀ j : ↥q, τ ≤ b j ^ 2) ∧
        ∀ t ≤ τ, ∀ f : ↥(chartForcing s e K (α : ℝ)),
          ∃ u : ↥q → ℝ → EU → ℝ, ∀ j : ↥q,
            let A := fun z y ↦ complexHeatMatrix L (metricMatrix (w z) (e (i j)) (L y))
            let g := fun p : ParabolicPoint EU ↦ f.val.1
              ((e (i j)).val.symm (L p.space), projIcc 0 1 zero_le_one p.time)
            u j 0 = 0 ∧ IsParabolicC2On (cylinder (c j) (b j) t) (u j) ∧
            (∀ p ∈ cylinder (c j) (b j) t, HasDerivAt (fun z ↦ u j z p.space)
              (matrixLap (A p.time p.space) (fderiv ℝ (fderiv ℝ (u j p.time)) p.space)
                + g p) p.time) ∧
            eParabolicC2HolderGaugeOn α (cylinder (c j) (b j) t) (u j) ≤ ↑(H * ‖f‖₊) ∧
            Controlled α (ε * ‖f‖₊) (cylinder (c j) (r j) t) (lower (u j)) ∧
            Controlled α (ε * ‖f‖₊) (cylinder (c j) (r j) t) (fun p ↦
              χ j p.space * g p - (deriv (fun z ↦ χ j p.space * u j z p.space) p.time -
                matrixLap (A p.time p.space)
                  (fderiv ℝ (fderiv ℝ (χ j * u j p.time)) p.space))) := by
  have hidx : ∀ x, ∃ i : ↥s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i) := by
    intro x
    obtain ⟨j, hj, hsrc, htarget⟩ := hc x
    exact ⟨⟨j, hj⟩, hsrc, htarget⟩
  choose i hsrc hmem using hidx
  let c (x : X) := L.symm ((e (i x)).val x)
  have hcx (x) : L (c x) = (e (i x)).val x := L.apply_symm_apply _
  have hx (x) : L (c x) ∈ interior (K (i x)) := (hcx x).symm ▸ hmem x
  choose b hb hb₁ hsub hH using fun x ↦ exists_chart_cutoff_control L
    (i x) (hx x) (hk (i x)) hw hS hp ha hl
  choose H hcontrol using hH
  let r (x : X) := b x / 2
  have hr (x) : 0 < r x := half_pos (hb x)
  have hrb (x) : r x < b x := half_lt_self (hb x)
  obtain ⟨q, ρ, χ, hρ, hn, hsum, hs, hχ⟩ :=
    partition_in_real_balls L i c r hr hsrc (fun _ ↦ rfl)
  refine ⟨i, c, b, r, fun x ↦ ⟨hsrc x, hmem x, hcx x, hr x, hrb x, hb₁ x, hsub x⟩,
    q, ρ, χ, hρ, hn, hsum, hs, hχ, q.sup H, ?_⟩
  intro ε hε
  choose δ hδ hsmall hsolve using fun j : ↥q ↦
    hcontrol j (r j) (hrb j) (χ j) ((hχ j).1.of_le (by simp)) ε hε
  obtain ⟨τ, hτ, ht, hle⟩ := simultaneous_time δ hδ
  refine ⟨τ, hτ, ht, fun j ↦ (hle j).trans (hsmall j), ?_⟩
  intro t htt f
  choose u hu using fun j : ↥q ↦ hsolve j t (htt.trans (hle j)) f
  refine ⟨u, ?_⟩
  intro j A g
  obtain ⟨h0, hd, he, hg, hlow, herr⟩ := hu j
  have hm : H j ≤ q.sup H := Finset.le_sup (f := H) j.property
  exact ⟨h0, hd, he, hg.trans (ENNReal.coe_le_coe.mpr
    (mul_le_mul_of_nonneg_right hm (by positivity))), hlow, herr⟩

end KAWA
