module

public import EForce
import all EForce
public import EFormula

/-! # Compactness of stationary lifts from compactness of their Laplacians -/

public section
noncomputable section
namespace KAWA.Elliptic
open Filter Set LeanGeometry
open scoped Topology Manifold ContDiff NNReal Matrix.Norms.Elementwise
set_option maxHeartbeats 3900000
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

private theorem affine_estimate {B A N Z Y R : ℝ} (hB : 1 ≤ B)
    (h₁ : Z ≤ B * Y) (h₂ : Y ≤ N + 3*A) (h₃ : N ≤ 1/(2*B)*Z + R*A) :
    Z ≤ 2*B*(R+3)*A := by
  have hb : 0 < B := by linarith
  have h := h₁.trans (mul_le_mul_of_nonneg_left
    (h₂.trans (add_le_add_left h₃ _)) hb.le)
  have he : B * (1/(2*B)*Z) = Z/2 := by field_simp
  linarith only [h,he]

/-- An estimate with an explicit sup norm term, so even the constants
in the kernel of the Laplacian require no additional normalization. -/
theorem lift_norm (hp : IsKahler p)
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < a) (hl : a < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : FunR) (v : ↥D) (g : ↥G),
      (∀ x (t : ↥J), v.val.1 (x,t) = t.val*u x) →
      (∀ x t, g.val.1 (x,t) = metricTrace hp (ddC n X u) x) →
      ∀ M : ℝ, ‖g‖ ≤ M → (∀ x, ‖u x‖ ≤ M) → ‖v‖ ≤ C*M := by
  refine (frozen_residual hp hU hK hc ha hl).elim fun _ hh ↦ hh.elim fun L hL ↦ ?_
  let B := 1 + ‖L.symm.toContinuousLinearMap‖
  have hB : 1 ≤ B := le_add_of_nonneg_right (norm_nonneg _)
  have hb : 0 < B := zero_lt_one.trans_le hB
  refine (time_interpolation (s := s) (e := e) (fun i ↦ (hU i).1)
    (fun i ↦ (hU i).2.1) (fun i ↦ (hK i).1) ha hl
    (show 0 < 1/(2*B) by positivity)).elim fun R h ↦ ?_
  have hr := zero_lt_one.trans_le h.1
  refine ⟨2*B*(R+3), by positivity, fun u v g hv hg M hm hu ↦ ?_⟩
  have heq (x) (t : ↥J) : (T v - L v).val.1 (x,t) = t.val * (g.val.1 (x,t) - 0) := by
    rw [heat_lift_eq hp hK hc L hL.2.2.1 u v hv,hg,sub_zero]
  have hd := (time_factor_norm ha hl g (T v - L v) 0
    (show ‖(0:ℝ)‖ ≤ ‖g‖ by rw [norm_zero]; exact norm_nonneg _) heq).trans
      (mul_le_mul_of_nonneg_left hm (by norm_num))
  have ht := h.2 u v hv M ((norm_nonneg _).trans hm) hu
  have hn : ‖v‖ ≤ B*‖L v‖ := by
    calc
      _ = ‖L.symm.toContinuousLinearMap (L v)‖ := by simp
      _ ≤ _ := (L.symm.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  have hs : ‖L v‖ ≤ ‖T v‖ + 3*M := by
    have h' := (norm_sub_le (T v) (T v - L v)).trans (add_le_add le_rfl hd)
    rwa [sub_sub_cancel] at h'
  exact affine_estimate hB hn hs ht

/-- A common subsequence for the scalar functions and their traces
converges at the level of the graph, including all its real jets. -/
theorem lift_cauchy (hp : IsKahler p)
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < a) (hl : a < 1)
    (u : ℕ → FunR) (v : ℕ → ↥D) (g : ℕ → ↥G)
    (hv : ∀ i x (t : ↥J), (v i).val.1 (x,t) = t.val*u i x)
    (hg : ∀ i x t, (g i).val.1 (x,t) = metricTrace hp (ddC n X (u i)) x)
    {f : X → ℝ} (ht : TendstoUniformly (fun i ↦ ⇑(u i)) f atTop)
    (hcau : CauchySeq g) : CauchySeq v := by
  refine (lift_norm hp hU hK hc ha hl).elim fun C h ↦ ?_
  have hC := h.1
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let M := (ε/2)/C
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨N,hN⟩ := uniform_tail ht hM
  obtain ⟨L,hL⟩ := Metric.cauchySeq_iff.mp hcau M hM
  refine ⟨max N L,fun i hi j hj ↦ ?_⟩
  have hgm := hL i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)
  rw [dist_eq_norm] at hgm ⊢
  have hu := hN i ((le_max_left _ _).trans hi) j ((le_max_left _ _).trans hj)
  have hvm (x : X) (t : ↥J) :
      (v i - v j).val.1 (x,t) = t.val * (u i - u j) x := by
    exact (congrArg₂ (· - ·) (hv i x t) (hv j x t)).trans (mul_sub _ _ _).symm
  have hgg (x : X) (t : ↥J) :
      (g i - g j).val.1 (x,t) = metricTrace hp (ddC n X (u i - u j)) x := by
    rw [map_sub,map_sub]
    exact congrArg₂ (· - ·) (hg i x t) (hg j x t)
  exact (h.2 _ _ _ hvm hgg M hgm.le hu).trans_lt
    ((mul_div_cancel₀ _ hC.ne').trans_lt (half_lt_self hε))

end KAWA.Elliptic
