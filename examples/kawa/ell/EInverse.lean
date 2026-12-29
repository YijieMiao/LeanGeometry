module

public import EGradient
public import ETime
public import EHeat
public import ETrace

/-! # A Schauder bound for the augmented elliptic inverse on smooth data -/

public section
noncomputable section
namespace KAWA.Elliptic
open Filter Set LeanGeometry
open scoped Topology Manifold ContDiff NNReal Matrix.Norms.Elementwise
set_option maxHeartbeats 3500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 480000
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "G" => (chartForcing s e K a)
local notation "D" => (potentialDomain s e K U a)
local notation "P" => ChartPoints s K
local notation "π" => (chartPoint (s := s) (K := K) e)
local notation "T" => (potentialTime (s := s) (e := e) (K := K) (U := U) (α := a))
local notation "τ" => (Subtype.mk 1 (right_mem_Icc.mpr zero_le_one) : ↥J)
open scoped ComplexOrder
open KAWA.Mass
variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem bound_of_slice (g : ↥G) (u : X → ℝ) (he : ∀ x t, g.val.1 (x,t) = u x)
    (N : ℝ) (hn : 0 ≤ N) (hu : ∀ x, ‖u x‖ ≤ N)
    (hh : ∀ i : ↥s, ∀ y ∈ K i, ∀ z ∈ K i, ∀ d : ℝ, dist y z ^ 2 ≤ d →
      ‖u ((e i).val.symm y) - u ((e i).val.symm z)‖ ≤ N * d^(a/2)) : ‖g‖ ≤ N := by
  apply (holderGraph.norm_le_iff g hn).mpr
  constructor
  · rintro ⟨x,t⟩
    rw [he]
    exact hu x
  rintro ⟨i,b,d⟩
  let r := dist b.val.2 d.val.2 ^ 2 + |b.val.1-d.val.1|
  have hr : dist b.val.2 d.val.2 ^ 2 ≤ r := le_add_of_nonneg_right (abs_nonneg _)
  have h0 := Real.rpow_nonneg ((sq_nonneg _).trans hr) (a/2)
  dsimp only
  rw [he,he,norm_div,Real.norm_of_nonneg h0]
  rcases h0.eq_or_lt with h0|h0
  · rw [← h0,div_zero]; exact hn
  exact (div_le_iff₀ h0).mpr (hh i _ b.property.2 _ d.property.2 _ hr)

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
/-- On time-linear lifts the time field satisfies a spatial interpolation
bound. The coefficient on the full graph norm is prescribed first. -/
theorem time_interpolation
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hK : ∀ i, IsCompact (K i)) (ha : 0 < a) (hl : a < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (u : FunR) (v : ↥D),
      (∀ (x : X) (t : ↥J), v.val.1 (x,t) = t.val * u x) →
      ∀ M : ℝ, 0 ≤ M → (∀ x, ‖u x‖ ≤ M) → ‖T v‖ ≤ ε*‖v‖ + B*M := by
  obtain ⟨B,hB,h⟩ := slice_modulus (s := s) (e := e) ho hk hK ha hl hε
  refine ⟨B,hB,fun u v hv M hm hu ↦ ?_⟩
  have he := potentialTime_eq_of_time_mul u v hv
  have h₁ : M ≤ ε*‖v‖ + B*M :=
    (le_mul_of_one_le_left hm hB).trans (le_add_of_nonneg_left (mul_nonneg hε.le (norm_nonneg _)))
  have hτ (x) : v.val.1 (x,τ) = u x := (hv x τ).trans (one_mul _)
  exact bound_of_slice (T v) (fun x ↦ v.val.1 (x,τ)) (fun x t ↦ (he x t).trans (hτ x).symm)
    _ (hm.trans h₁) (fun x ↦ (congrArg norm (hτ x)).le.trans ((hu x).trans h₁))
    (h v M hm (fun x ↦ (congrArg norm (hτ x)).le.trans (hu x)))

/-- Identify the forcing of a time-linear lift everywhere on the
space-time cylinder, using the actual frozen heat operator. -/
theorem heat_lift_eq (hp : IsKahler p)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (L : ↥D ≃L[ℝ] ↥G)
    (hL : ∀ v (b : P), (L v).val.1 (π b) =
      chartHeat (fun r : P ↦ metricMatrix p (e r.1) r.2.val.2) v b)
    (u : FunR) (v : ↥D) (hv : ∀ x (t : ↥J), v.val.1 (x,t) = t.val * u x)
    (x : X) (t : ↥J) :
    (T v - L v).val.1 (x,t) = t.val * metricTrace hp (ddC n X u) x := by
  refine (hc x).elim fun i hi ↦ ?_
  have hx := hi.2.1
  have hz := hi.2.2
  let b : P := ⟨⟨i,hi.1⟩,⟨(t.val,(e i).val x),t.property,interior_subset hz⟩⟩
  have hb : π b = (x,t) := Prod.ext ((e i).val.left_inv hx) rfl
  have h := (hL v b).trans (chartHeat_time_mul hp hK u v hv b)
  rw [hb] at h
  change (T v).val.1 (x,t) - (L v).val.1 (x,t) = _
  exact (congrArg₂ (· - ·) (potentialTime_eq_of_time_mul u v hv x t) h).trans (sub_sub_cancel _ _)

private theorem absorb_graph {B A N Z Y C : ℝ} (hB : 1 ≤ B)
    (h₁ : Z ≤ B * Y) (h₂ : Y ≤ N + 3*A) (h₃ : N ≤ 1/(2*B)*Z + C*A) :
    Z ≤ 2*B*(C+3)*A := by
  have hb : 0 < B := by linarith
  have h := h₁.trans (mul_le_mul_of_nonneg_left
    (h₂.trans (add_le_add_left h₃ _)) hb.le)
  have he : B * (1/(2*B)*Z) = Z/2 := by field_simp
  linarith only [h,he]

variable [NeZero n] [ConnectedSpace X]

/-- The linear estimate is for a fixed atlas and a fixed background metric.
The constant is chosen before the smooth datum, its representative and
the normalized solution. The norm includes the real spatial Hessian. -/
theorem elliptic_inverse_bound (hp : IsKahler p)
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < a) (hl : a < 1)
    (L : ↥D ≃L[ℝ] ↥G)
    (hL : ∀ v (b : P), (L v).val.1 (π b) =
      chartHeat (fun r : P ↦ metricMatrix p (e r.1) r.2.val.2) v b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : FunR) (g : ↥G), (∀ x t, g.val.1 (x,t) = f x) →
      ∃ (u : FunR) (v : ↥D) (c : ℝ), (∀ x (t : ↥J), v.val.1 (x,t) = t.val*u x) ∧
        (∀ x, metricTrace hp (ddC n X u) x + c = f x) ∧
        ‖(v,c)‖ ≤ C*‖g‖ := by
  let B := 1 + ‖L.symm.toContinuousLinearMap‖
  have hB : 1 ≤ B := le_add_of_nonneg_right (norm_nonneg _)
  have hb : 0 < B := zero_lt_one.trans_le hB
  refine (normalized_trace_unique_bound hp).elim fun A h ↦ ?_
  have hA := h.1
  have htr := h.2
  refine (time_interpolation (s := s) (e := e) (fun i ↦ (hU i).1)
    (fun i ↦ (hU i).2.1) (fun i ↦ (hK i).1) ha hl (show 0 < 1/(2*B) by positivity)).elim fun R h ↦ ?_
  have hR := h.1
  have hinterp := h.2
  let C := 2*B*(R*A+3)
  have hC : 0 < C := by unfold C; have := zero_lt_one.trans_le hR; positivity
  refine ⟨max C 1,lt_max_of_lt_left hC,fun f g hg ↦ ?_⟩
  refine (htr f).exists.elim fun z h ↦ ?_
  have he := h.2.1
  have hz := h.2.2
  have hfg := ((holderGraph.norm_le_iff g (norm_nonneg _)).mp le_rfl).1
  have hbnd := hz ‖g‖ (norm_nonneg _) (fun x ↦ by
    rw [← Real.norm_eq_abs,← hg x τ]; exact hfg _)
  have hc' := (Real.norm_eq_abs z.2).le.trans hbnd.1
  have hu := hbnd.2
  refine (exists_time_mul hU hK hc ha hl z.1).elim fun v hv ↦ ?_
  refine ⟨z.1,v,z.2,hv,he,?_⟩
  have heq (x) (t : ↥J) : (T v - L v).val.1 (x,t) = t.val * (g.val.1 (x,t) - z.2) := by
    rw [heat_lift_eq hp hK hc L hL z.1 v hv,hg,← he x,add_sub_cancel_right]
  have hd := time_factor_norm ha hl g (T v - L v) z.2 hc' heq
  have ht := hinterp z.1 v hv (A*‖g‖) (mul_nonneg hA.le (norm_nonneg _)) (by
    simpa only [Real.norm_eq_abs] using hu)
  rw [← mul_assoc R] at ht
  have hn : ‖v‖ ≤ B*‖L v‖ := by
    calc
      _ = ‖L.symm.toContinuousLinearMap (L v)‖ := by simp
      _ ≤ _ := (L.symm.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  have hs : ‖L v‖ ≤ ‖T v‖ + 3*‖g‖ := by
    have h := (norm_sub_le (T v) (T v - L v)).trans (add_le_add le_rfl hd)
    rwa [sub_sub_cancel] at h
  change max ‖v‖ ‖z.2‖ ≤ _
  exact max_le ((absorb_graph hB hn hs ht).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _)))
    (hc'.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)))

end KAWA.Elliptic
