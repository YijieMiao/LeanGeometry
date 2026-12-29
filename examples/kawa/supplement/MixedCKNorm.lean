module

public import OpenHigher
public import MixedFrameBound
public import MixedInvarianceOverlap
public import MixedFrameType
public import KahlerParallel

/-!
# The mixed covariant Cᵏ norm of a real (1,1)-form

KAWA §2.3, p. 8. The covariant derivative appends its new argument
at the front. The first p derivative slots are of type (1,0), the next
q of type (0,1), and the final two slots give the (1,1) components of
the form. The background connection preserves types by
`RealChart.christoffel_chartJ`. The sum takes a separate supremum for
each pair. The real supremum is zero on the empty set.
-/

public section
noncomputable section
namespace KAWA.OpenDomain
open Set Filter Complex RealChart TopologicalSpace
open scoped Manifold ContDiff ENNReal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

/-- The order is outermost derivative first, followed by the two form slots. -/
@[expose] def formSlots (p q : ℕ) (i : Fin (2 + (p+q))) : Bool :=
  decide (i.val < p ∨ i.val = p+q)

@[expose] def mixedAt (b g : ↥(closedForms n X)) (p q : ℕ) (e : Chart n X) (z : V) : ℝ :=
  mixedNorm (chartMetric b e z) (chartJ n) (formSlots p q)
    (covariantJet (christoffel (chartMetric b e)) (chartForm g e) (p+q) z)

@[expose] def mixedSize (b g : ↥(closedForms n X)) (p q : ℕ) (x : X) : ℝ :=
  mixedAt b g p q ⟨chartAt V x,chart_mem_atlas _ _⟩ (chartAt V x x)

/-- Real tensors use the pairs p ≤ q from §2.3. -/
@[expose] def mixedOrders (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (k+1)) ×ˢ (Finset.range (k+1))).filter
    (fun i ↦ i.1 ≤ i.2 ∧ i.1 + i.2 ≤ k)

theorem mem_mixedOrders {k p q : ℕ} :
    (p,q) ∈ mixedOrders k ↔ p ≤ q ∧ p+q ≤ k := by
  simp only [mixedOrders,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  omega

/-- Each supremum is taken before summation. -/
@[expose] def formCKNorm (b g : ↥(closedForms n X)) (k : ℕ) (K : Set X) : ℝ :=
  ∑ i ∈ mixedOrders k, sSup (mixedSize b g i.1 i.2 '' K)

theorem formCKNorm_empty (b g : ↥(closedForms n X)) (k : ℕ) :
    formCKNorm b g k ∅ = 0 := by
  simp [formCKNorm,Real.sSup_empty]

private theorem norm_nonnegative {m : ℕ} (a : V →L[ℝ] V →L[ℝ] ℝ) (T : V [×m]→L[ℝ] ℝ) :
    0 ≤ metricNorm a T := by
  unfold metricNorm
  split
  · exact Real.sqrt_nonneg _
  · exact le_rfl

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]

theorem mixedSize_eq (hb : IsKahler b) (g : ↥(closedForms n X)) (p q : ℕ)
    (e : Chart n X) {x : X} (he : x ∈ e.val.source) :
    mixedSize b g p q x = mixedAt b g p q e (e.val x) := by
  let a : Chart n X := ⟨chartAt V x,chart_mem_atlas _ _⟩
  have ha : x ∈ a.val.source := mem_chart_source _ _
  exact chartForm_mixedNorm_change b isOpen_univ (fun i z hz _ ↦ hb i z hz)
    g a e (mem_univ x) ha he (p+q) (formSlots p q)

theorem mixedSize_le_intrinsicSize (hb : IsKahler b) (g : ↥(closedForms n X))
    {p q k : ℕ} (h : p+q ≤ k) (x : X) :
    mixedSize b g p q x ≤ intrinsicSize b g k x := by
  let e : Chart n X := ⟨chartAt V x,chart_mem_atlas _ _⟩
  have he : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source he
  have hp (v : V) (hv : v ≠ 0) : 0 < chartMetric b e (e.val x) v v := by
    rw [chartMetric_apply b e hz]
    exact hb e _ hz v hv
  rw [mixedSize_eq hb g p q e he,intrinsicSize_eq hb g k e he]
  unfold mixedAt realJetSize
  refine (mixedNorm_le (chartMetric_symm b e hz) hp (chartMetric_chartJ b e hz)
    chartJ_sq _ _).trans ?_
  apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg fun _ _ ↦ norm_nonnegative _ _)
  exact Finset.single_le_sum (f := fun j ↦ metricNorm (chartMetric b e (e.val x))
    (covariantJet (christoffel (chartMetric b e)) (chartForm g e) j (e.val x)))
    (fun _ _ ↦ norm_nonnegative _ _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

theorem formCKNorm_le (hb : IsKahler b) (g : ↥(closedForms n X))
    {K : Set X} {k : ℕ} {C : ℝ} (h : ∀ x ∈ K, intrinsicSize b g k x ≤ C) :
    formCKNorm b g k K ≤ ∑ _i ∈ mixedOrders k, |C| := by
  rcases K.eq_empty_or_nonempty with he | hn
  · rw [he,formCKNorm_empty]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine Finset.sum_le_sum fun i hi ↦ csSup_le (hn.image _) ?_
  rintro _ ⟨x,hx,rfl⟩
  have hle : i.1 + i.2 ≤ k := (mem_mixedOrders.mp hi).2
  exact ((mixedSize_le_intrinsicSize hb g hle x).trans (h x hx)).trans (le_abs_self _)

end KAWA.OpenDomain
