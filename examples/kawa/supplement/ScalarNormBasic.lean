module

public import ScalarNormLimit
import LeanGeometry.Geometry.Kahler.GlobalPotential
import LeanGeometry.KahlerRicciFlow.ShiftJets

/-!
# Supremum and order zero identities for the scalar norm

The order zero summand is the ordinary absolute value. Each component
of the scalar sum is bounded on the whole manifold, so the real
supremum agrees with the least upper bound whenever X is nonempty.
-/

public section
noncomputable section
namespace KAWA
open Set RealChart
open scoped Manifold ContDiff

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

theorem scalarMixedSize_zero (hb : IsKahler b) (f : FunR) (x : X) :
    scalarMixedSize b f 0 0 x = |f x| := by
  let e : Chart n X := ⟨chartAt V x,chart_mem_atlas _ _⟩
  have he : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source he
  have hp : ∀ v ≠ 0, 0 < chartMetric b e (e.val x) v v := by
    intro v hv
    rw [chartMetric_apply b e hz]
    exact hb _ _ hz v hv
  obtain ⟨a,ha⟩ := exists_metric_frame (chartMetric_symm b e hz) hp
  rw [scalarMixedSize_eq hb f 0 0 e he,scalarMixedAt,mixedNorm_eq hp a ha,
    covariantJet_zero,mixedFrameNorm]
  simp [mixedComponent_apply,scalarTensor,e.val.left_inv he,Real.sqrt_sq_eq_abs]

theorem scalarCKNorm_zero (hb : IsKahler b) (f : FunR) :
    scalarCKNorm b f 0 = sSup (range (fun x ↦ |f x|)) := by
  have h : OpenDomain.mixedOrders 0 = {(0,0)} := by
    ext ⟨p,q⟩
    rw [OpenDomain.mem_mixedOrders,Finset.mem_singleton,Prod.mk.injEq]
    omega
  rw [scalarCKNorm,h,Finset.sum_singleton]
  simp only [funext (scalarMixedSize_zero hb f)]

theorem scalarMixedSize_bddAbove (hb : IsKahler b) (f : FunR) (p q : ℕ) :
    BddAbove (range (scalarMixedSize b f p q)) := by
  classical
  obtain ⟨s,e,L,hL,hcover⟩ := exists_compact_chart_cover n X
  have h (i : X) : ∃ C : ℝ, ∀ z ∈ L i, scalarMixedAt b f p q (e i) z ≤ C := by
    obtain ⟨hk,hs⟩ := hL i
    obtain ⟨A,_,ha⟩ := scalarMixedAt_bound hb (p+q) (e i) hk hs
    have hd (j : ℕ) : ContinuousOn (iteratedFDeriv ℝ j (f ∘ (e i).val.symm)) (L i) :=
      fun z hz ↦ ((smooth_in_chart f (e i) (hs hz)).continuousAt_iteratedFDeriv
        (by simp)).continuousWithinAt
    choose D hD using fun j ↦ hk.exists_bound_of_continuousOn (hd j)
    let B := ∑ j ∈ Finset.range (p+q+1), |D j|
    refine ⟨A * B,fun z hz ↦ ha f z hz B (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_ p q le_rfl⟩
    intro j hj
    exact ((hD j z hz).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j ↦ |D j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  choose C hC using h
  refine ⟨∑ i ∈ s, |C i|,?_⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨i,hi,he,hx⟩ := hcover x
  rw [scalarMixedSize_eq hb f p q (e i) he]
  exact ((hC i _ (interior_subset hx)).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i ↦ |C i|) (fun _ _ ↦ abs_nonneg _) hi)

/-- Every individual mixed pointwise derivative is bounded by the whole norm. -/
theorem scalarMixedSize_le_scalarCKNorm (hb : IsKahler b) (f : FunR) (x : X)
    {p q k : ℕ} (hpq : p ≤ q) (h : p+q ≤ k) :
    scalarMixedSize b f p q x ≤ scalarCKNorm b f k := by
  have hn (i : ℕ × ℕ) : 0 ≤ sSup (range (scalarMixedSize b f i.1 i.2)) := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨y,rfl⟩
    unfold scalarMixedSize scalarMixedAt mixedNorm
    split
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  let A := fun i : ℕ × ℕ ↦ sSup (range (scalarMixedSize b f i.1 i.2))
  have hl : scalarMixedSize b f p q x ≤ A (p,q) :=
    le_csSup (scalarMixedSize_bddAbove hb f p q) (mem_range_self (f := scalarMixedSize b f p q) x)
  have hr : A (p,q) ≤ ∑ i ∈ OpenDomain.mixedOrders k, A i :=
    Finset.single_le_sum (f := A) (fun i _ ↦ hn i) (OpenDomain.mem_mixedOrders.mpr ⟨hpq,h⟩)
  exact hl.trans hr

end KAWA
