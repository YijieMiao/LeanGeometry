module

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! # Exactness of a closed one-form on the punctured affine plane

Use the segment integral from each of two opposite points. The two open
domains overlap along the complement of a real line, which is connected
because its codimension is three. Equality up to a single additive
constant on this overlap permits gluing the primitive.
-/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Topology
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1400000

private def reach (a : V) : Set V := {z | ∃ f : V →L[ℝ] ℝ, 0 < f a ∧ 0 < f z}

private theorem reach_open (a : V) : IsOpen (reach a) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨f,ha,hx⟩
  exact Filter.mem_of_superset ((isOpen_lt continuous_const f.continuous).mem_nhds hx)
    fun y hy ↦ ⟨f,ha,hy⟩

private theorem reach_of_notMem {a z : V} (ha : a ≠ 0)
    (hz : z ∉ Submodule.span ℝ {a}) : z ∈ reach a := by
  have ht : IsClosed (segment ℝ a z) := by
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  have h0 : (0 : V) ∉ segment ℝ a z := by
    rintro ⟨u,v,_,_,huv,h⟩
    by_cases hv : v = 0
    · rw [hv,add_zero] at huv
      rw [hv,huv,zero_smul,one_smul,add_zero] at h
      exact ha h
    apply hz
    apply ((Submodule.span ℝ {a}).smul_mem_iff hv).mp
    rw [eq_neg_of_add_eq_zero_right h]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.subset_span (mem_singleton a)))
  obtain ⟨f,u,hu,hf⟩ := geometric_hahn_banach_point_closed (convex_segment a z) ht h0
  rw [map_zero] at hu
  exact ⟨f,hu.trans (hf a (left_mem_segment ℝ a z)),hu.trans (hf z (right_mem_segment ℝ a z))⟩

private theorem reach_cover {a z : V} (ha : a ≠ 0) (hz : z ≠ 0) :
    z ∈ reach a ∨ z ∈ reach (-a) := by
  by_cases h : z ∈ Submodule.span ℝ {a}
  · obtain ⟨f,hf⟩ := geometric_hahn_banach_point_point (show (0 : V) ≠ z from hz.symm)
    rw [map_zero] at hf
    have hfa : f a ≠ 0 := by
      obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp h
      intro h0
      rw [map_smul,h0,smul_zero] at hf
      exact (lt_irrefl _ hf)
    rcases lt_or_gt_of_ne hfa with hl|hr
    · exact Or.inr ⟨f,by rw [map_neg]; exact neg_pos.mpr hl,hf⟩
    · exact Or.inl ⟨f,hr,hf⟩
  exact Or.inl (reach_of_notMem ha h)

private theorem reach_inter {a : V} (ha : a ≠ 0) :
    reach a ∩ reach (-a) = (↑(Submodule.span ℝ {a}) : Set V)ᶜ := by
  ext z
  constructor
  · rintro ⟨⟨f,hfa,hfz⟩,⟨g,hga,hgz⟩⟩ h
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp h
    rw [map_smul,smul_eq_mul] at hfz hgz
    rw [map_neg] at hga
    have hr := pos_of_mul_pos_left hfz hfa.le
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le (neg_pos.mp hga).le)) hgz
  · intro hz
    refine ⟨reach_of_notMem ha hz,reach_of_notMem (neg_ne_zero.mpr ha) ?_⟩
    intro he
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp he
    exact hz (Submodule.mem_span_singleton.mpr ⟨-r,by simpa using hr⟩)

private theorem overlap_connected {a : V} (ha : a ≠ 0) :
    IsPreconnected (reach a ∩ reach (-a)) := by
  rw [reach_inter ha]
  apply IsConnected.isPreconnected
  apply isConnected_compl_of_one_lt_codim
  rw [← Module.finrank_eq_rank]
  have dim : Module.finrank ℝ V = 4 := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
  have ht := (Submodule.span ℝ {a}).finrank_quotient_add_finrank
  rw [dim,finrank_span_singleton ha] at ht
  exact_mod_cast (show 1 < Module.finrank ℝ (V ⧸ Submodule.span ℝ {a}) by omega)

variable (β : V → V →L[ℝ] ℝ)
  (hs : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ β z)
  (h : ∀ z, z ≠ 0 → ∀ u v, fderiv ℝ β z u v = fderiv ℝ β z v u)

include hs h in
private theorem reach_deriv (a z : V) (hz : z ∈ reach a) :
    HasFDerivAt (fun x ↦ curveIntegral β (Path.segment a x)) (β z) z := by
  obtain ⟨f,ha,hz⟩ := hz
  let U := {x | 0 < f x}
  have hn (x : V) (hx : x ∈ U) : x ≠ 0 := by
    rintro rfl
    exact (lt_irrefl _ ((show (0 : ℝ) < f 0 from hx).trans_le (map_zero f).le))
  have ho : IsOpen U := isOpen_lt continuous_const f.continuous
  have hc : Convex ℝ U := convex_halfSpace_gt f.isLinear 0
  exact (hc.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    (dω := fderiv ℝ β) («ω» := β)
    (fun x hx ↦ ((hs x (hn x hx)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx u _ v _ ↦ h x (hn x hx) u v)
    (show a ∈ U from ha) (show z ∈ U from hz)).hasFDerivAt (ho.mem_nhds hz)

include hs h in
/-- A smooth closed real one-form on the punctured complex affine plane is exact. -/
theorem punctured_primitive : ∃ f : V → ℝ, ∀ z, z ≠ 0 → HasFDerivAt f (β z) z := by
  classical
  obtain ⟨a,ha⟩ := exists_ne (0 : V)
  let F := fun a x : V ↦ curveIntegral β (Path.segment a x)
  have hd (a x : V) (hx : x ∈ reach a) : HasFDerivAt (F a) (β x) x :=
    reach_deriv β hs h a x hx
  obtain ⟨c,hc⟩ := ((reach_open a).inter (reach_open (-a))).exists_eq_add_of_fderiv_eq
    (𝕜 := ℝ) (f := F a) (g := F (-a)) (overlap_connected ha)
    (fun x hx ↦ (hd _ x hx.1).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hd _ x hx.2).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hd _ x hx.1).fderiv.trans (hd _ x hx.2).fderiv.symm)
  refine ⟨(reach a).piecewise (F a) (fun x ↦ F (-a) x + c),?_⟩
  intro z hz
  rcases reach_cover ha hz with hp|hm
  · apply (hd a z hp).congr_of_eventuallyEq
    filter_upwards [(reach_open a).mem_nhds hp] with x hx
    exact piecewise_eq_of_mem _ _ _ hx
  · apply ((hd (-a) z hm).add_const c).congr_of_eventuallyEq
    filter_upwards [(reach_open (-a)).mem_nhds hm] with x hx
    by_cases hx' : x ∈ reach a
    · rw [piecewise_eq_of_mem _ _ _ hx']
      exact hc ⟨hx',hx⟩
    exact piecewise_eq_of_notMem _ _ _ hx'

include hs h in
/-- The same primitive is smooth on the whole punctured plane. -/
theorem punctured_smooth_primitive :
    ∃ f : V → ℝ, ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ f z ∧ HasFDerivAt f (β z) z := by
  obtain ⟨f,hf⟩ := punctured_primitive β hs h
  have ho : IsOpen ({0}ᶜ : Set V) := isClosed_singleton.isOpen_compl
  have ht : ContDiffOn ℝ ∞ f ({0}ᶜ : Set V) := by
    apply (contDiffOn_infty_iff_fderiv_of_isOpen ho).mpr
    refine ⟨fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt,?_⟩
    have hb : ContDiffOn ℝ ∞ β ({0}ᶜ : Set V) := fun z hz ↦ (hs z hz).contDiffWithinAt
    exact hb.congr (fun z hz ↦ (hf z hz).fderiv)
  exact ⟨f,fun z hz ↦ ⟨ht.contDiffAt (ho.mem_nhds hz),hf z hz⟩⟩

end KAWA.Ruled
