module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Two nested cutoffs inside an arbitrary measuring chart

The outer cutoff is identically one on the entire support of the
translation cutoff. A larger ball remains available for the local estimate.
-/

public section
namespace KAWA.LocalShift
open Set Filter
open scoped Topology NNReal ContDiff

variable {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "EU" => EuclideanSpace ℝ ι

/-- The two cutoff radii and a strictly larger measurement radius are
chosen independently of the variation, time and shift. -/
theorem exists_shift_pair (L : EU ≃L[ℝ] V) {K : Set V} {x : V} (hx : x ∈ interior K) :
    let y := L.symm x
    ∃ r R : ℝ≥0, r < R ∧ MapsTo L (Metric.closedBall y (R : ℝ)) K ∧
      ∃ χ η : EU → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
        tsupport χ ⊆ Metric.ball y (r : ℝ) ∧ χ y = 1 ∧
        ContDiff ℝ 1 η ∧ tsupport η ⊆ Metric.ball y (r : ℝ) ∧
        ∀ z ∈ tsupport χ, η z = 1 := by
  intro y
  have h : K ∈ 𝓝 (L y) := by
    rw [show L y = x from L.apply_symm_apply _]
    exact mem_interior_iff_mem_nhds.mp hx
  obtain ⟨R,hR,hm⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (L.continuous.continuousAt.preimage_mem_nhds h)
  obtain ⟨r,h₁,hr⟩ := exists_between hR
  obtain ⟨b,h₂,hb⟩ := exists_between h₁
  obtain ⟨a,h₃,ha⟩ := exists_between h₂
  obtain ⟨d,hd,hda⟩ := exists_between h₃
  let χ : ContDiffBump y := ⟨d,a,hd,hda⟩
  let η : ContDiffBump y := ⟨a,b,h₃,ha⟩
  refine ⟨⟨r,h₁.le⟩,⟨R,hR.le⟩,hr,fun _ hz => hm hz,χ,η,χ.contDiff,
    fun _ => ⟨χ.nonneg,χ.le_one⟩,?_,χ.eventuallyEq_one.self_of_nhds,η.contDiff,?_,?_⟩
  · rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (ha.trans hb)
  · rw [η.tsupport_eq]
    exact Metric.closedBall_subset_ball hb
  · rw [χ.tsupport_eq]
    exact fun _ hz => η.one_of_mem_closedBall hz

end KAWA.LocalShift
