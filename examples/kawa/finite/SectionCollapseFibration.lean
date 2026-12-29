module

public import SectionCollapse
public import SectionCollapsePullback
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Module

/-! # The sufficient direction from KAWA (4.6), p. 36

The only properties of the putative Fano fibration used after (4.6)
are holomorphicity and a dimension drop. We first allow arbitrary local
ambient dimensions, provided the differential has rank less than n.
For a smooth target of dimension less than n this follows automatically.
-/

public section
noncomputable section
namespace KAWA
open Set Filter Matrix
open scoped ContDiff Manifold Topology ENNReal ComplexOrder
local notation "V(" d ")" => (Fin d → ℂ)
local notation "J(" d ")" => 𝓘(ℂ,V(d))
variable {n m : ℕ} {X Y : Type*}
  [TopologicalSpace X] [ChartedSpace V(n) X] [IsManifold J(n) ω X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [ChartedSpace V(m) Y] [IsManifold J(m) ω Y]
  {b a : ↥(closedForms n X)} {q : ↥(closedForms m Y)}
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

/-- A pulled back Hermitian form with pointwise deficient rank has zero top
power. Its smooth representative gives nefness directly. -/
theorem nef_and_zero_of_local_pullback (hb : IsKahler b)
    (hlocal : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ∃ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℂ) (L : Matrix (Fin k) (Fin n) ℂ),
        A.PosDef ∧ L.rank < n ∧ metricMatrix a e z = Lᴴ * A * L) :
    IsNef n X (classOf n X a) ∧ topPowerIntegral hb a = 0 := by
  constructor
  · refine (nef_iff n X b a hb).mpr fun ε hε ↦ ⟨0,?_⟩
    rw [map_zero,add_zero]
    refine (isKahler_iff_posDef _).mpr fun e z hz ↦
      ⟨_,?_,metricMatrix_eval (a + ε • b) e hz⟩
    obtain ⟨k,A,L,hA,_,he⟩ := hlocal e z hz
    rw [metricMatrix_add,he]
    exact PosDef.posSemidef_add (hA.posSemidef.conjTranspose_mul_mul_same L)
      (metricMatrix_posDef (hb.smul hε) e hz)
  have hz : relativeDet hb a = 0 := by
    funext x
    let e := achart V(n) x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    obtain ⟨k,A,L,_,hr,he⟩ := hlocal e _ (e.val.map_source hx)
    have hd : (Lᴴ * A * L).det = 0 := by
      by_contra h
      have hlt := (rank_mul_le_right (Lᴴ * A) L).trans_lt hr
      rw [rank_of_det_ne_zero h,Fintype.card_fin] at hlt
      exact (lt_irrefl n) hlt
    rw [relativeDet_chart hb a e hx,he,hd,Complex.zero_re,zero_div]
    rfl
  simp only [topPowerIntegral,hz,Pi.zero_apply,MeasureTheory.integral_zero,mul_zero]

variable [Nonempty X]

/-- In particular, every ambient local realization of a pullback satisfying
the rank condition suffices for the extinction calculation. -/
theorem collapse_of_local_pullback (hb : IsKahler b) {r : ℝ} (hr : 0 < r)
    (hclass : classOf n X b = r • firstChernClass b hb + classOf n X a)
    (hlocal : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ∃ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℂ) (L : Matrix (Fin k) (Fin n) ℂ),
        A.PosDef ∧ L.rank < n ∧ metricMatrix a e z = Lᴴ * A * L) :
    let T := r / (2 * Real.pi)
    0 < T ∧ flowTime b = ENNReal.ofReal T ∧
      (∀ t : ℝ, 0 ≤ t →
        (classOf n X b - (2 * Real.pi * t) • firstChernClass b hb ∈ kahlerCone n X ↔ t < T)) ∧
      classOf n X b - (2 * Real.pi * T) • firstChernClass b hb = classOf n X a ∧
      IsNef n X (classOf n X a) ∧ classOf n X a ∉ kahlerCone n X ∧
      topPowerIntegral hb a = 0 ∧
      (∃ w, IsForwardMaximal b w (ENNReal.ofReal T)) ∧
      ∀ w, IsForwardMaximal b w (ENNReal.ofReal T) →
        (∀ t ∈ Ico 0 T, classOf n X (w t) =
          classOf n X a + (r - 2 * Real.pi * t) • firstChernClass b hb ∧
          classOf n X (w t) = (1 - 2 * Real.pi * t / r) • classOf n X b +
            (2 * Real.pi * t / r) • classOf n X a) ∧
        (letI := moduleTopology ℝ (H11 n X)
         Tendsto (fun t ↦ classOf n X (w t)) (𝓝[<] T) (𝓝 (classOf n X a))) ∧
        (¬ ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hb w t) ∧
        Tendsto (flowVol hb w) (𝓝[<] T) (𝓝 0) ∧ singularitySet w T = univ := by
  intro T
  obtain ⟨hn,hz⟩ := nef_and_zero_of_local_pullback hb hlocal
  have hk : classOf n X a ∉ kahlerCone n X :=
    fun h ↦ (topPowerIntegral_pos_of_mem hb h).ne' hz
  obtain ⟨ht,he⟩ := shifted_lifespan hb hn hk hr hb (hclass.trans (add_comm _ _))
  have hT : 0 < T := div_pos hr (mul_pos zero_lt_two Real.pi_pos)
  refine ⟨hT,ht,?_,he,hn,hk,hz,forward_solution_at hb ht,?_⟩
  · intro t h
    rw [(classTime_spec n X b hb _).2.1 t h,← flowTime_eq_classTime hb,ht]
    exact ENNReal.ofReal_lt_ofReal_iff hT
  intro w hw
  have hc : ¬ ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hb w t := by
    obtain ⟨_,_,_,_,_,_,hiff,hall⟩ := noncollapse_at_finite_time hb hw
    exact hiff.mpr ((hall a he.symm).symm.trans hz)
  have hc' := collapsed_finite_time hb hw hc
  refine ⟨?_,(finite_class_limit_iff hb hw).mpr he,hc,hc'.2.2.2.1,hc'.2.2.2.2⟩
  intro t hs
  rw [hw.2.1.class_eq hb hs.1 ((ENNReal.ofReal_lt_ofReal_iff hT).mpr hs.2)]
  constructor
  · rw [hclass,sub_smul]
    module
  rw [hclass,sub_smul,one_smul,smul_add,smul_smul,div_mul_cancel₀ _ hr.ne']
  module

/-- KAWA (4.6) and the following calculation, for the manifold case of
the base allowed on p. 36. Any holomorphic map to a smaller dimensional
compact Kähler manifold suffices. No assumptions on the fibers are used. -/
theorem collapse_of_fibration_class [T2Space Y] [CompactSpace Y]
    (g : C^ω⟮J(n), X; J(m), Y⟯) (hd : m < n) (hb : IsKahler b) (hq : IsKahler q)
    {r : ℝ} (hr : 0 < r)
    (hclass : classOf n X b = r • firstChernClass b hb + holomorphicPullClass g (classOf m Y q)) :
    let T := r / (2 * Real.pi)
    0 < T ∧ flowTime b = ENNReal.ofReal T ∧
      (∀ t : ℝ, 0 ≤ t →
        (classOf n X b - (2 * Real.pi * t) • firstChernClass b hb ∈ kahlerCone n X ↔ t < T)) ∧
      classOf n X b - (2 * Real.pi * T) • firstChernClass b hb = holomorphicPullClass g (classOf m Y q) ∧
      IsNef n X (holomorphicPullClass g (classOf m Y q)) ∧ holomorphicPullClass g (classOf m Y q) ∉ kahlerCone n X ∧
      topPowerIntegral hb (holomorphicPull g q) = 0 ∧
      (∃ w, IsForwardMaximal b w (ENNReal.ofReal T)) ∧
      ∀ w, IsForwardMaximal b w (ENNReal.ofReal T) →
        (∀ t ∈ Ico 0 T, classOf n X (w t) =
          holomorphicPullClass g (classOf m Y q) + (r - 2 * Real.pi * t) • firstChernClass b hb ∧
          classOf n X (w t) = (1 - 2 * Real.pi * t / r) • classOf n X b +
            (2 * Real.pi * t / r) • holomorphicPullClass g (classOf m Y q)) ∧
        (letI := moduleTopology ℝ (H11 n X)
         Tendsto (fun t ↦ classOf n X (w t)) (𝓝[<] T) (𝓝 (holomorphicPullClass g (classOf m Y q)))) ∧
        (¬ ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hb w t) ∧
        Tendsto (flowVol hb w) (𝓝[<] T) (𝓝 0) ∧ singularitySet w T = univ := by
  rw [holomorphicPullClass_apply] at hclass ⊢
  apply collapse_of_local_pullback hb hr hclass
  intro e z hz
  let f := achart V(m) (g (e.val.symm z))
  have hx : g (e.val.symm z) ∈ f.val.source := mem_chart_source _ _
  let L := LinearMap.toMatrix' (fderiv ℂ (f.val ∘ g ∘ e.val.symm) z).toLinearMap
  exact ⟨m,_,L,metricMatrix_posDef hq f (f.val.map_source hx),
    L.rank_le_height.trans_lt hd,metricMatrix_holomorphicPull g q e f hz hx⟩

end KAWA
