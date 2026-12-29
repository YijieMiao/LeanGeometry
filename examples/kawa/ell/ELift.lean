module

public import JetPacking
public import LeanGeometry.Geometry.Kahler.MetricTrace
import all LeanGeometry.KahlerRicciFlow.HeatBounds
import Mathlib.Topology.Order.ProjIcc

/-!
# Linear time lifts in the zero-initial parabolic graph

For a spatial potential the path obtained by multiplying by time has
constant time derivative on the closed unit interval.
-/

public section
noncomputable section
namespace KAWA.Elliptic
open Set Filter Cutoff LeanGeometry
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal Matrix.Norms.Elementwise Topology Manifold ContDiff

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1800000

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "J" => Icc (0 : ℝ) 1

private theorem compact_control {A : Set V} (hk : IsCompact A)
    {β : ℝ≥0} (hl : β ≤ 1)
    {f : ℝ × V → M} (hf : ∀ p ∈ J ×ˢ A, ContDiffAt ℝ 1 f p) :
    ∃ B : ℝ≥0, Controlled β B (parabolicCylinder J A) (fun p ↦ f (p.time,p.space)) := by
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hk
  have hloc : LocallyLipschitzOn (J ×ˢ A) f := by
    intro p hp
    obtain ⟨N, W, hW, hN⟩ := (hf p hp).exists_lipschitzOnWith
    exact ⟨N, W, mem_nhdsWithin_of_mem_nhds hW, hN⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hc
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn hL.continuousOn
  let B : ℝ≥0 := ⟨max D 0, le_max_right _ _⟩
  let Q := parabolicCylinder J A
  let g := fun p : ParabolicPoint V ↦ f (p.time,p.space)
  have hb (p : ParabolicPoint V) (hp : p ∈ Q) : ‖g p‖ ≤ B :=
    (hD _ ⟨hp.1,hp.2⟩).trans (le_max_left _ _)
  have hz : HolderWith (2 * B) 0 (Q.domRestrict g) :=
    holderWith_zero_of_norm_le (fun p ↦ hb p p.2)
  have hLip : LipschitzWith L (Q.domRestrict g) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    apply (hL.dist_le_mul (p.val.time,p.val.space) ⟨p.2.1,p.2.2⟩
      (q.val.time,q.val.space) ⟨q.2.1,q.2.2⟩).trans
    apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
    rw [Prod.dist_eq, Real.dist_eq]
    have hp : p.val.time ∈ J := p.property.1
    have hq : q.val.time ∈ J := q.property.1
    exact max_le_max (Real.self_le_rpow_of_le_one (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [hp.1,hq.2], by linarith [hp.2,hq.1]⟩) (by norm_num)) le_rfl
  have hB : B ≤ max (2 * B) L :=
    le_max_of_le_left (by rw [two_mul]; exact le_add_right le_rfl)
  exact ⟨_,fun p hp ↦ (hb p hp).trans (NNReal.coe_le_coe.mpr hB),
    hz.of_le_of_le hLip.holderWith (by positivity) hl⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {α : ℝ}

local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯
local notation "D" => (potentialDomain s e K U α)
local notation "T" => (potentialTime (s := s) (e := e) (K := K) (U := U) (α := α))

/-- The time field of any linear lift is the original datum, also at both endpoints. -/
theorem potentialTime_eq_of_time_mul (u : FunR) (v : ↥D)
    (hv : ∀ (x : X) (t : ↥J), v.val.1 (x,t) = t.val * u x)
    (x : X) (t : ↥J) : (T v).val.1 (x,t) = u x := by
  change v.val.2.1.val.1 (x,t) = u x
  have hd : HasDerivWithinAt (fun r : ℝ ↦ r * u x) (v.val.2.1.val.1 (x,t)) J t.val := by
    refine ((v.property.1 x).2 t).congr_of_mem ?_ t.property
    intro r hr
    rw [projIcc_of_mem _ hr]
    exact (hv x ⟨r,hr⟩).symm
  have ht : HasDerivWithinAt (fun r : ℝ ↦ r * u x) (u x) J t.val := by
    exact ((hasDerivAt_id' t.val).mul_const (u x)).hasDerivWithinAt.congr_deriv (one_mul _)
  exact (hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t.val t.property)).symm.trans
    (ht.derivWithin (uniqueDiffOn_Icc zero_lt_one t.val t.property))

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

private theorem time_mul_jets (a : Chart n X) {A : Set V}
    (hk : IsCompact A) (he : A ⊆ a.val.target) (u : FunR) :
    let f := fun t : ℝ ↦ (fun x ↦ t * u x) ∘ a.val.symm
    let Q := J ×ˢ A
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ p ∈ Q, ContDiffAt ℝ 2 (f p.1) p.2) ∧
      ContinuousOn (fun p ↦ fderiv ℝ (f p.1) p.2) Q ∧
      ContinuousOn (fun p ↦ fderiv ℝ (fderiv ℝ (f p.1)) p.2) Q ∧
      ∀ p ∈ Q, ‖fderiv ℝ (f p.1) p.2‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ (f p.1)) p.2‖ ≤ B := by
  intro f Q
  let h := u ∘ a.val.symm
  have hs (p : ℝ × V) (hp : p ∈ Q) : ContDiffAt ℝ ∞ h p.2 :=
    smooth_in_chart u a (he hp.2)
  have h₁ (p : ℝ × V) (hp : p ∈ Q) : ContDiffAt ℝ ∞ (fderiv ℝ h) p.2 :=
    (hs p hp).fderiv_right (by simp)
  have h₂ (p : ℝ × V) (hp : p ∈ Q) : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ h)) p.2 :=
    (h₁ p hp).fderiv_right (by simp)
  have hf (t : ℝ) : f t = t • h := rfl
  have hc₁ : ContinuousOn (fun p ↦ fderiv ℝ (f p.1) p.2) Q := by
    simp_rw [hf, fderiv_const_smul_field, Pi.smul_apply]
    exact fun p hp ↦ continuousAt_fst.continuousWithinAt.smul
      (((h₁ p hp).continuousAt.comp continuousAt_snd).continuousWithinAt)
  have hc₂ : ContinuousOn (fun p ↦ fderiv ℝ (fderiv ℝ (f p.1)) p.2) Q := by
    simp_rw [hf, fderiv_const_smul_field, Pi.smul_apply]
    exact fun p hp ↦ continuousAt_fst.continuousWithinAt.smul
      (((h₂ p hp).continuousAt.comp continuousAt_snd).continuousWithinAt)
  have hc : IsCompact Q := isCompact_Icc.prod hk
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hc₁
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hc₂
  refine ⟨max 0 (max B C), le_max_left _ _, ?_, hc₁, hc₂, fun p hp ↦ ?_⟩
  · intro p hp
    exact (contDiffAt_const.mul (hs p hp)).of_le (by simp)
  exact ⟨(hB p hp).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hC p hp).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

private theorem time_mul_levi (a : Chart n X) {A : Set V}
    (hk : IsCompact A) (he : A ⊆ a.val.target) {β : ℝ≥0} (hl : β ≤ 1) (u : FunR) :
    ∃ B : ℝ≥0, Controlled β B (parabolicCylinder J A)
      (fun p ↦ chartLevi (fun x ↦ p.time * u x) a p.space) := by
  let f := fun p : ℝ × V ↦ p.1 • metricMatrix (ddC n X u) a p.2
  have hf (p : ℝ × V) (hp : p ∈ J ×ˢ A) : ContDiffAt ℝ 1 f p :=
    (contDiffAt_fst.smul ((metricMatrix_smooth (ddC n X u) a (he hp.2)).comp p
      contDiffAt_snd)).of_le (by simp)
  obtain ⟨B,hB⟩ := compact_control hk hl hf
  have heq (p : ParabolicPoint V) (hp : p ∈ parabolicCylinder J A) :
      chartLevi (fun x ↦ p.time * u x) a p.space = f (p.time,p.space) := by
    change chartLevi (p.time • u) a p.space = p.time • metricMatrix (ddC n X u) a p.space
    rw [← metricMatrix_smul, ← map_smul, metricMatrix_ddC _ _ (he hp.2)]
    rfl
  refine ⟨B,fun p hp ↦ (congrArg norm (heq p hp)).trans_le (hB.1 p hp), ?_⟩
  have hed : (parabolicCylinder J A).domRestrict
        (fun p ↦ chartLevi (fun x ↦ p.time * u x) a p.space) =
      (parabolicCylinder J A).domRestrict (fun p ↦ f (p.time,p.space)) :=
    funext fun p ↦ heq p p.property
  rw [hed]
  exact hB.2

/-- Every smooth spatial datum has a linear time lift in the parabolic graph. -/
theorem exists_time_mul
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < α) (hl : α < 1) (u : FunR) :
    ∃ v : ↥D, ∀ (x : X) (t : ↥J), v.val.1 (x,t) = t.val * u x := by
  let β : ℝ≥0 := ⟨α,ha.le⟩
  have hβ : β ≤ 1 := hl.le
  obtain ⟨g,hg⟩ := smooth_forcing hK hc ha hl (fun p ↦ u p.1)
    (u.contMDiff.comp contMDiff_fst)
  choose A hA hreal using fun i : ↥s ↦ time_mul_jets (e i)
    (hU i).2.2.2 (hU i).2.2.1 u
  choose C hC using fun i : ↥s ↦ time_mul_levi (e i) (hK i).1 (hK i).2 hβ u
  let B := ∑ i, A i
  let R := ∑ i, C i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ hA i
  have hA' (i : ↥s) : A i ≤ B :=
    Finset.single_le_sum (f := A) (fun j _ ↦ hA j) (Finset.mem_univ i)
  have hC' (i : ↥s) : C i ≤ R :=
    Finset.single_le_sum (f := C) (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  refine (exists_graph_of_jets (α := β) (τ := 1) (σ := id) (C := R)
    hc (fun i ↦ (hU i).1) (fun i ↦ (hU i).2.1) (fun _ h ↦ h) LipschitzWith.id hB
    (fun t x ↦ t * u x) (fun _ ↦ zero_mul _) g ?_ ?_ ?_).elim fun v hv ↦ ?_
  · intro x t
    rw [hg]
    exact ((hasDerivAt_id' t.val).mul_const (u x)).hasDerivWithinAt.congr_deriv (one_mul _)
  · intro i
    refine ⟨(hreal i).1,(hreal i).2.1,(hreal i).2.2.1,fun p hp ↦ ?_⟩
    exact ⟨((hreal i).2.2.2 p hp).1.trans (hA' i), ((hreal i).2.2.2 p hp).2.trans (hA' i)⟩
  · exact fun i ↦ (hC i).mono (Subset.refl _) (hC' i)
  refine ⟨v,fun x t ↦ ?_⟩
  have h := hv.2 t.val t.property x
  unfold potentialValue at h
  dsimp only at h
  rw [projIcc_of_mem _ t.property] at h
  exact h

end KAWA.Elliptic
