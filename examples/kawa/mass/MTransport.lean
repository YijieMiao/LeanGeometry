module

public import MWeight

/-!
# Weighted test functions on chart overlaps

The transition map takes the compact support of the original test into
the second chart. Extension by zero across the boundary uses compactness
of that image. Smoothness of the weight is needed only on the support.
-/

public section
noncomputable section
namespace KAWA.Mass
open Set Filter KAWA.CT
open scoped Topology Manifold ContDiff Distributions

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

private theorem moved_support (T : OpenPartialHomeomorph V V) {φ : V → ℝ}
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ T.source) (A : V → ℝ) :
    tsupport (T.target.indicator fun y => φ (T.symm y) * A (T.symm y)) ⊆ T '' tsupport φ := by
  refine closure_minimal ?_ (hc.image_of_continuousOn (T.continuousOn.mono hs)).isClosed
  intro y hy
  by_cases h : y ∈ T.target
  · refine ⟨T.symm y, subset_closure ?_, T.right_inv h⟩
    intro hz
    exact hy ((indicator_of_mem h _).trans ((congrArg (· * A (T.symm y)) hz).trans (zero_mul _)))
  · exact (hy (indicator_of_notMem h _)).elim

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- Transport a weighted scalar test from the first chart to the second
and extend by zero outside the overlap. -/
def transport (e f : Chart n X)
    (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ))
    (h : ∀ z ∈ tsupport φ, e.val.symm z ∈ f.val.source)
    (A : V → ℝ) (hA : ∀ z ∈ tsupport φ, ContDiffAt ℝ ∞ A z) :
    𝓓(⟨f.val.target, f.val.open_target⟩, ℝ) := by
  let T := e.val.symm.trans f.val
  let ψ := T.target.indicator fun y => φ (T.symm y) * A (T.symm y)
  have hs : tsupport φ ⊆ T.source := fun z hz => ⟨φ.tsupport_subset hz, h z hz⟩
  have hc := φ.hasCompactSupport.image_of_continuousOn (T.continuousOn.mono hs)
  have hψ : tsupport ψ ⊆ T '' tsupport φ := moved_support T φ.hasCompactSupport hs A
  refine ⟨ψ, contDiff_iff_contDiffAt.mpr ?_, hc.of_isClosed_subset (isClosed_tsupport _) hψ, ?_⟩
  · intro y
    by_cases hy : y ∈ tsupport ψ
    · obtain ⟨z, hz, rfl⟩ := hψ hy
      have ht := T.map_source (hs hz)
      have hd : ContDiffAt ℝ ∞ (fun t => φ t * A t) (T.symm (T z)) := by
        rw [T.left_inv (hs hz)]
        exact φ.contDiff.contDiffAt.mul (hA z hz)
      have hi : ContDiffAt ℝ ∞ T.symm (T z) :=
        ((chart_change_contDiffAt f e ht.1 ht.2).of_le (m := ∞) (by simp)).restrict_scalars ℝ
      apply (hd.comp (T z) hi).congr_of_eventuallyEq
      exact (T.open_target.eventually_mem ht).mono fun t hty => indicator_of_mem hty _
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hy)
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hψ hy
    exact f.val.map_source (h z hz)

theorem transport_tsupport_subset (e f : Chart n X)
    (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ))
    (h : ∀ z ∈ tsupport φ, e.val.symm z ∈ f.val.source)
    (A : V → ℝ) (hA : ∀ z ∈ tsupport φ, ContDiffAt ℝ ∞ A z) :
    tsupport (transport e f φ h A hA) ⊆ (f.val ∘ e.val.symm) '' tsupport φ :=
  moved_support (e.val.symm.trans f.val) φ.hasCompactSupport
    (fun z hz => ⟨φ.tsupport_subset hz, h z hz⟩) A

theorem transport_apply (e f : Chart n X)
    (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ))
    (h : ∀ z ∈ tsupport φ, e.val.symm z ∈ f.val.source)
    (A : V → ℝ) (hA : ∀ z ∈ tsupport φ, ContDiffAt ℝ ∞ A z)
    {x : X} (hx : x ∈ e.val.source) (hx' : x ∈ f.val.source) :
    transport e f φ h A hA (f.val x) = φ (e.val x) * A (e.val x) := by
  let T := e.val.symm.trans f.val
  change T.target.indicator (fun y => φ (e.val (f.val.symm y)) * A (e.val (f.val.symm y)))
    (f.val x) = _
  have ht : f.val x ∈ T.target := ⟨f.val.map_source hx', by
    change f.val.symm (f.val x) ∈ e.val.source
    rwa [f.val.left_inv hx']⟩
  rw [indicator_of_mem ht, f.val.left_inv hx']

theorem transport_zero (e f : Chart n X)
    (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ))
    (h : ∀ z ∈ tsupport φ, e.val.symm z ∈ f.val.source)
    (A : V → ℝ) (hA : ∀ z ∈ tsupport φ, ContDiffAt ℝ ∞ A z)
    {x : X} (hx : x ∉ e.val.source) (hx' : x ∈ f.val.source) :
    transport e f φ h A hA (f.val x) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hxψ
  obtain ⟨z, hz, heq⟩ := transport_tsupport_subset e f φ h A hA hxψ
  have he := f.val.injOn (h z hz) hx' heq
  exact hx (he ▸ e.val.map_target (φ.tsupport_subset hz))

variable [T2Space X] [CompactSpace X] {p : ↥(closedForms n X)}

/-- The density ratio and the two real components of the transformed
directions form a smooth multiplier on the support of the test. -/
theorem transport_factor_smooth (hp : IsKahler p) (e f : Chart n X)
    (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ))
    (h : ∀ z ∈ tsupport φ, e.val.symm z ∈ f.val.source)
    (l m : V →ₗ[ℝ] ℝ) (v w : V) :
    ∀ z ∈ tsupport φ, ContDiffAt ℝ ∞ (fun y =>
      ((modelFactor n * (metricMatrix p f (f.val (e.val.symm y))).det.re) *
        (modelFactor n * (metricMatrix p e y).det.re)⁻¹) *
      (l (fderiv ℂ (f.val ∘ e.val.symm) y v) * m (fderiv ℂ (f.val ∘ e.val.symm) y w))) z := by
  intro z hz
  have he : z ∈ e.val.target := φ.tsupport_subset hz
  have hf := f.val.map_source (h z hz)
  have ht := chart_change_contDiffAt e f he (h z hz)
  have hd (u : V) (b : V →ₗ[ℝ] ℝ) :
      ContDiffAt ℝ ∞ (fun y => b (fderiv ℂ (f.val ∘ e.val.symm) y u)) z := by
    have hc := (ht.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := u))
    exact b.toContinuousLinearMap.contDiff.contDiffAt.comp z (hc.restrict_scalars ℝ)
  refine ContDiffAt.mul (ContDiffAt.mul (contDiffAt_const.mul ?_) ?_) ((hd v l).mul (hd w m))
  · have hs := (metricMatrix_det_smooth hp f hf).comp z
      ((ht.of_le (m := ∞) (by simp)).restrict_scalars ℝ)
    exact hs
  · exact (contDiffAt_const.mul (metricMatrix_det_smooth hp e he)).inv
      (mul_pos (modelFactor_pos n) (metricMatrix_det_pos hp e he)).ne'

end KAWA.Mass
