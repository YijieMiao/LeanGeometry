module

public import RuledRicci
public import RuledSectionImage
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Localization of the hyperplane class in KAWA Example 3.16

On the complement of the line at infinity use the logarithm of the squared
norm of the last coordinate divided by the squared norm of its projective
lift. A cutoff makes the potential globally smooth without changing its
complex Hessian on the prescribed compact complement.
-/

public section
noncomputable section
namespace KAWA.Ruled

open Set Filter IsManifold
open scoped Topology Manifold ContDiff
local notation "V" => (Fin 2 → ℂ)
local notation "G" => C^∞⟮𝓘(ℝ,V), Surface; 𝓘(ℝ,ℝ), ℝ⟯
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

private def ratioZ (j : Bool) (z : V) : ℝ :=
  ‖point false j z 2‖ ^ 2 / ambientD j z

private theorem ratioZ_smooth (j : Bool) (z : V) : ContDiffAt ℝ ∞ (ratioZ j) z := by
  have hp : ContDiffAt ℝ ∞ (fun z ↦ point false j z 2) z :=
    ((point_smooth false j 2).of_le (m := ∞) (by simp)).contDiffAt.restrict_scalars ℝ
  exact (hp.norm_sq ℝ).div (ambientD_smooth j z) (ambientD_pos j z).ne'

private theorem ratioZ_change (e f : Chart 2 Surface) (z : V)
    (h : e.val.symm z ∈ f.val.source) :
    ratioZ (fiberIndex e) z = ratioZ (fiberIndex f) (f.val (e.val.symm z)) := by
  obtain ⟨i,j,rfl⟩ := chart_cases e
  obtain ⟨k,l,rfl⟩ := chart_cases f
  let y := (chart k l).val ((chart i j).val.symm z)
  have hn : point i j z (slot k l) ≠ 0 := ((overlap i j k l z).mp h).2
  have hp : point false l y 2 = point false j z 2 / point i j z (slot k l) := by
    unfold y
    rw [transition]
    cases i <;> cases j <;> cases k <;> cases l <;>
      simp [point,slot] at hn ⊢ <;> field_simp
  rw [fiberIndex_chart,fiberIndex_chart,ratioZ,ratioZ,(weights i j k l z h).2,
    Complex.normSq_eq_norm_sq]
  change _ = ‖point false l y 2‖ ^ 2 / ambientD l y
  rw [hp,norm_div,div_pow,div_div]

private def rho (x : Surface) : ℝ :=
  ratioZ (fiberIndex (achart V x)) (chartAt V x x)

private theorem rho_chart (e : Chart 2 Surface) (z : V) :
    rho (e.val.symm z) = ratioZ (fiberIndex e) z :=
  (ratioZ_change e (achart V (e.val.symm z)) z (mem_chart_source _ _)).symm

private theorem rho_continuous : Continuous rho := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  let e := achart V x
  have he : x ∈ e.val.source := mem_chart_source _ _
  refine ((ratioZ_smooth (fiberIndex e) (e.val x)).continuousAt.comp
    (e.val.continuousAt he)).congr ?_
  filter_upwards [e.val.open_source.eventually_mem he] with y hy
  simp only [Function.comp_apply,← rho_chart,e.val.left_inv hy]

private theorem rho_pos (x : Surface) (hx : x ∉ range hyperplane) : 0 < rho x := by
  rw [range_hyperplane] at hx
  obtain ⟨i,j,hi,_⟩ := cover x
  have h : x ∈ (chart i false).val.source := ⟨hi,hx⟩
  have he := rho_chart (chart i false) ((chart i false).val x)
  rw [(chart i false).val.left_inv h,fiberIndex_chart] at he
  rw [he,ratioZ]
  exact div_pos (by simp [point]) (ambientD_pos _ _)

private def truncateLog (δ t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t / δ - 1) * Real.log t

private theorem truncateLog_smooth {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    ContDiffAt ℝ ∞ (truncateLog δ) t := by
  by_cases ht : t = 0
  · subst t
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds (half_pos hδ)] with y hy
    have h : 2 * y / δ - 1 ≤ 0 := by
      rw [sub_nonpos,div_le_iff₀ hδ]
      linarith
    rw [truncateLog,Real.smoothTransition.zero_of_nonpos h,zero_mul]
  exact (Real.smoothTransition.contDiffAt.comp t
    (((contDiffAt_const.mul contDiffAt_id).div_const δ).sub contDiffAt_const)).mul
    (contDiffAt_id.log ht)

private def potential (δ : ℝ) (hδ : 0 < δ) : G := by
  letI : IsManifold 𝓘(ℝ,V) ∞ Surface := real_smooth_manifold
  refine ⟨truncateLog δ ∘ rho,?_⟩
  intro x
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have he := subset_maximalAtlas (I := 𝓘(ℝ,V)) (n := ∞) e.property
  have h := contMDiffAt_iff_contDiffAt.mpr ((truncateLog_smooth hδ _).comp (e.val x)
    (ratioZ_smooth (fiberIndex e) _))
  apply (h.comp x (contMDiffAt_of_mem_maximalAtlas he hx)).congr_of_eventuallyEq
  filter_upwards [e.val.open_source.eventually_mem hx] with y hy
  simp only [Function.comp_apply,← rho_chart,e.val.left_inv hy]

private theorem cancel (δ : ℝ) (hδ : 0 < δ) (e : Chart 2 Surface) (z : V)
    (hz : δ < rho (e.val.symm z)) :
    (ambientForm + ddC 2 Surface (potential δ hδ)).val e z = 0 := by
  let j := fiberIndex e
  let g : V → ℂ := fun y ↦ point false j y 2
  have h₀ : z ∈ e.val.target := by rw [target_eq]; trivial
  have h : δ < ratioZ j z := by rwa [rho_chart] at hz
  have hn : g z ≠ 0 := by
    intro he
    have h' : 0 < ratioZ j z := hδ.trans h
    change 0 < ‖g z‖ ^ 2 / ambientD j z at h'
    simp [he] at h'
  have hg : ContDiffAt ℂ ω g z := (point_smooth false j 2).contDiffAt
  have hc : (Real.log ∘ ambientD j) + (potential δ hδ ∘ e.val.symm) =ᶠ[𝓝 z]
      fun y ↦ Real.log (Complex.normSq (g y)) := by
    filter_upwards [(ratioZ_smooth j z).continuousAt.eventually (lt_mem_nhds h),
      hg.continuousAt.eventually_ne hn] with y hy hy'
    have ht : 1 ≤ 2 * ratioZ j y / δ - 1 := by
      rw [le_sub_iff_add_le,le_div_iff₀ hδ]
      linarith
    change Real.log (ambientD j y) + truncateLog δ (rho (e.val.symm y)) = _
    rw [rho_chart,truncateLog,Real.smoothTransition.one_of_one_le ht,one_mul]
    change Real.log (ambientD j y) + Real.log (‖g y‖ ^ 2 / ambientD j y) = _
    rw [Complex.normSq_eq_norm_sq,Real.log_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy'))
      (ambientD_pos j y).ne',add_sub_cancel]
  change ambientForm.val e z + (ddC 2 Surface (potential δ hδ)).val e z = 0
  rw [ambientForm_apply,localDDC,ddC_apply _ _ h₀,
    ← extDeriv_dC_add ((log_ambientD_smooth j z).of_le (by simp))
      ((smooth_in_chart (potential δ hδ) e h₀).of_le (by simp))]
  exact (localDDC_congr hc).trans (extDeriv_dC_log_normSq_zero hg hn)

/-- A representative localized away from any compact set disjoint from H.
The vanishing holds in every chart on an open neighborhood of the entire set. -/
theorem localized_away (K : Set Surface) (hK : IsCompact K)
    (hd : Disjoint K (range hyperplane)) :
    ∃ p : ↥(closedForms 2 Surface), classOf 2 Surface p = a ∧
      ∃ N : Set Surface, IsOpen N ∧ K ⊆ N ∧
        ∀ (e : Chart 2 Surface) z, e.val.symm z ∈ N → p.val e z = 0 := by
  have hs : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ < rho x := by
    rcases K.eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn h rho_continuous.continuousOn
    have hp := rho_pos x (Set.disjoint_left.mp hd hx)
    exact ⟨rho x / 2,half_pos hp,fun _ hy ↦ (half_lt_self hp).trans_le (hmin hy)⟩
  obtain ⟨δ,hδ,hδK⟩ := hs
  refine ⟨(2 * Real.pi)⁻¹ • (ambientForm + ddC 2 Surface (potential δ hδ)),?_,
    {x | δ < rho x},isOpen_lt continuous_const rho_continuous,fun x hx ↦ hδK x hx,?_⟩
  · rw [map_smul,a,(class_eq_iff 2 Surface _ ambientForm).mpr ⟨potential δ hδ,rfl⟩]
  · intro e z hz
    change (2 * Real.pi)⁻¹ • (ambientForm + ddC 2 Surface (potential δ hδ)).val e z = 0
    rw [cancel δ hδ e z hz,smul_zero]

/-- Topological support of the form, allowing every affine chart at each point. -/
@[expose] def formSupport (p : ↥(closedForms 2 Surface)) : Set Surface :=
  closure {x | ∃ e : Chart 2 Surface, x ∈ e.val.source ∧ p.val e (e.val x) ≠ 0}

/-- The support assertion following (3.34). The choice can be made simultaneously
inside a prescribed open set containing H and away from the exceptional divisor. -/
theorem supported_representative (U : Set Surface) (hu : IsOpen U)
    (hH : range hyperplane ⊆ U) :
    ∃ p : ↥(closedForms 2 Surface), classOf 2 Surface p = a ∧
      formSupport p ⊆ U ∧ Disjoint (formSupport p) (range exceptional) ∧
      ∀ (e : Chart 2 Surface) z, e.val.symm z ∈ range exceptional → p.val e z = 0 := by
  let K := Uᶜ ∪ range exceptional
  have hK : IsCompact K := (hu.isClosed_compl.union embedding_exceptional.isClosed_range).isCompact
  have hd : Disjoint K (range hyperplane) := by
    rw [Set.disjoint_left]
    rintro x (hx|hx) h
    · exact hx (hH h)
    · exact Set.disjoint_left.mp disjoint_sections hx h
  obtain ⟨p,hp,N,hN,hKN,h0⟩ := localized_away K hK hd
  have hs : formSupport p ⊆ Nᶜ := by
    refine closure_minimal ?_ hN.isClosed_compl
    rintro x ⟨e,he,hn⟩ hx
    exact hn (h0 e (e.val x) (by rwa [e.val.left_inv he]))
  refine ⟨p,hp,?_,?_,fun e z hz ↦ h0 e z (hKN (Or.inr hz))⟩
  · intro x hx
    by_contra h
    exact hs hx (hKN (Or.inl h))
  · exact Set.disjoint_left.mpr fun _ hx hy ↦ hs hx (hKN (Or.inr hy))

end KAWA.Ruled
