module

public import CTLogModel
public import CTUpperTest
public import LeanGeometry.Geometry.Complex.AnalyticSet
public import LeanGeometry.Geometry.Kahler.GlobalPotential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # From (2.1) and smooth contact tests to the classical Levi inequality -/

public section
noncomputable section
namespace KAWA.CT
open Set Filter
open scoped Topology
variable {X : Type*} [TopologicalSpace X] {x : X} {u v w : X → WithBot ℝ}
set_option maxHeartbeats 850000

open scoped ContDiff Manifold
variable {n : ℕ} [ChartedSpace (Fin n → ℂ) X]
local notation "E" => (Fin n → ℂ)
local notation "I" => 𝓘(ℂ,E)
local notation "J" => 𝓘(ℝ,E)

private theorem log_smooth {N : ℕ} {f : Fin N → X → ℂ}
    (hf : ∀ i, ContMDiffAt I 𝓘(ℂ,ℂ) ω (f i) x) (hn : squareSum f x ≠ 0) :
    ContMDiffAt J 𝓘(ℝ,ℝ) ∞ (fun y ↦ Real.log (squareSum f y)) x := by
  rw [contMDiffAt_iff_source,ModelWithCorners.range_eq_univ,contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt]
  let e := chartAt E x
  have hh (i : Fin N) : ContDiffAt ℝ ∞ (f i ∘ e.symm) (e x) := by
    have h := contMDiffAt_iff_source.mp ((hf i).of_le (m := ∞) (by simp))
    rw [ModelWithCorners.range_eq_univ,contMDiffWithinAt_univ,contMDiffAt_iff_contDiffAt] at h
    exact h.restrict_scalars ℝ
  have hs : ContDiffAt ℝ ∞ (squareSum f ∘ e.symm) (e x) :=
    ContDiffAt.sum (s := Finset.univ) (f := fun i y ↦ ‖f i (e.symm y)‖ ^ 2) fun i _ ↦ (hh i).norm_sq ℝ
  have he : (squareSum f ∘ e.symm) (e x) ≠ 0 := by
    rwa [Function.comp_apply,e.left_inv (mem_chart_source E x)]
  exact hs.log he

theorem LogModelAt.smooth (h : LogModelAt n u x) (hx : u x ≠ ⊥) :
    ContMDiffAt J 𝓘(ℝ,ℝ) ∞ (fun y ↦ (u y).unbotD 0) x := by
  obtain ⟨N,_,δ,_,f,g,h⟩ := h
  obtain ⟨hf,hg,he⟩ := h.self_of_nhds
  have hn : squareSum f x ≠ 0 := fun hz ↦ hx (by rw [he,poleLog_bot.mpr hz,WithBot.bot_add])
  have hc : ContinuousAt (squareSum f) x :=
    tendsto_finsetSum Finset.univ fun i _ ↦ ((hf i).continuousAt.norm.pow 2).tendsto
  have hδ : ContMDiffAt J 𝓘(ℝ,ℝ) ∞ (fun _ : X ↦ δ) x := contMDiffAt_const
  apply ((hδ.mul (log_smooth hf hn)).add hg).congr_of_eventuallyEq
  filter_upwards [h,hc.eventually_ne hn] with y hy hny
  rw [hy.2.2,poleLog,ite_eq_right hny,← WithBot.coe_add,WithBot.unbotD_coe]
  rfl

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]

/-- A smooth germ can be used verbatim as a global upper test. -/
theorem extend_smooth_germ {a : X → ℝ}
    (h : ∀ᶠ y in 𝓝 x, ContMDiffAt J 𝓘(ℝ,ℝ) ∞ a y) :
    ∃ g : C^∞⟮J, X; 𝓘(ℝ,ℝ), ℝ⟯, (g : X → ℝ) =ᶠ[𝓝 x] a := by
  let : IsManifold J ∞ X := real_smooth_manifold
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp h
  obtain ⟨θ,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) J
    ho.isClosed_compl (isClosed_singleton (x := x)) (disjoint_singleton_right.mpr (not_not.mpr hx))
  have hs : ContMDiff J 𝓘(ℝ,ℝ) ∞ (fun y ↦ θ y * a y) := by
    intro y
    by_cases hy : y ∈ U
    · exact (θ.contMDiff y).mul (hU hy)
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [h0.filter_mono (nhds_le_nhdsSet (show y ∈ Uᶜ from hy))] with z hz
    rw [hz,zero_mul]
  refine ⟨⟨_,hs⟩,?_⟩
  filter_upwards [h1.filter_mono (nhds_le_nhdsSet (mem_singleton x))] with y hy
  change θ y * a y = a y
  rw [hy,one_mul]

variable {b p : ↥(closedForms n X)} {c : ℝ}
open scoped MatrixOrder ComplexOrder

theorem UpperLeviAt.classical_bound (h : UpperLeviAt b p c u x)
    (hm : ∀ y, LogModelAt n u y) (hx : u x ≠ ⊥)
    (e : Chart n X) (z : E) (hz : z ∈ e.val.target) (he : e.val.symm z = x) :
    c • metricMatrix b e z ≤ metricMatrix p e z +
      leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (u y).unbotD 0) ∘ e.val.symm)) z) := by
  subst x
  have hf := (hm _).weak.continuousAt.eventually_ne hx
  obtain ⟨g,hg⟩ := extend_smooth_germ (hf.mono fun y hy ↦ (hm y).smooth hy)
  have heq : ∀ᶠ y in 𝓝 (e.val.symm z), u y = ↑(g y) := by
    filter_upwards [hf,hg] with y hy hgy
    obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp hy
    rw [hgy,← hr,WithBot.unbotD_coe]
  have hi := h g heq.self_of_nhds (heq.mono fun _ hy ↦ hy.le) e z hz rfl
  have hcomp := hg.comp_tendsto (e.val.continuousAt_symm hz)
  rw [metricMatrix_add,metricMatrix_ddC g e hz,
    (hcomp.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)] at hi
  exact hi

end KAWA.CT
