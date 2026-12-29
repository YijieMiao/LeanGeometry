module

public import LeanGeometry.KahlerRicciFlow.ShiftJets
public import ERicciBound
public import ERicciJet
public import ESpatial
public import YCZero
public import LeanGeometry.KahlerRicciFlow.CalabiBackgroundBound
import all LeanGeometry.KahlerRicciFlow.CalabiBackgroundBound

/-! # The uniform differential inequality along the Calabi continuity path -/

public section
noncomputable section
namespace KAWA.Elliptic
open KAWA.Yau
open KAWA.Mass
open Filter Set Matrix
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder Matrix.Norms.Elementwise
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Tns" => (Fin n → Mat)

private theorem combine_lower {L t Y A B S : ℝ}
    (ht : -(A*(1+S)) ≤ t) (hy : Y ≤ B*(1+S)) (hl : t-S-Y ≤ L) :
    -((A+B+1)*(1+S)) ≤ L := by linarith only [ht,hy,hl]

private theorem chart_calabi_lower (hp : IsKahler p) (F : FunR)
    (e : Chart n X) {K : Set V} (hK : IsCompact K) (ht : K ⊆ e.val.target)
    {N : ℝ} (hN : 0 < N) :
    ∃ A : ℝ, 0 < A ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 0 < k →
      ∀ (q : ↥(closedForms n X)) (hq : IsKahler q),
      (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
      ∀ z ∈ K,
      (∀ v : V, N⁻¹ * p.val e z ![v,Complex.I • v] ≤ q.val e z ![v,Complex.I • v] ∧
        q.val e z ![v,Complex.I • v] ≤ N * p.val e z ![v,Complex.I • v]) →
      -(A*(1+calabiFunction hp hq (e.val.symm z))) ≤
        complexLaplacian hq (calabiFunction hp hq) (e.val.symm z) := by
  obtain ⟨B,hB,hjet⟩ := ricci_jet_bound hp F e hK ht
  obtain ⟨M,hM,hbound⟩ := exists_metric_inverse_bound hp e hK ht hN
  obtain ⟨Y,hY,hy⟩ := exists_background_contraction_bound hp e hK ht hN
  let P := (n:ℝ)*M*Real.sqrt (M^3)
  let W := max B (max M P)
  have hb : B ≤ W := le_max_left _ _
  have hm : M ≤ W := (le_max_left M P).trans (le_max_right _ _)
  have hw : P ≤ W := (le_max_right M P).trans (le_max_right _ _)
  obtain ⟨A,hA,hR⟩ := ricci_terms_lower n (hB.trans_le hb)
  refine ⟨A+Y+1,by positivity,?_⟩
  intro s hs k hk q hq he z hz hc
  have htz := ht hz
  obtain ⟨hG,hQ⟩ := hbound q hq z hz hc
  obtain ⟨hr,hj,hΓ⟩ := hjet s hs k hk q hq he z hz
  let G := metricMatrix q e z
  let R := metricMatrix (ricciForm q hq) e
  let D := fun i ↦ chernSymbol q e z i - chernSymbol p e z i
  let Γ := fun i ↦ chernSymbol p e z i
  let J := fun i : Fin n ↦ wirtinger R z (Pi.single i 1)
  let S := calabiFunction hp hq (e.val.symm z)
  let t := Real.sqrt (1+S)
  have hS : 0 ≤ S := calabiFunction_nonneg hp hq _
  have ht' : 1 ≤ t := Real.one_le_sqrt.mpr (le_add_of_nonneg_right hS)
  have hs₁ : S = calabiEnergy p q e z := calabiFunction_apply hp hq e htz
  have hd : ‖D‖ ≤ W*t := by
    unfold t
    rw [hs₁]
    exact (symbol_bound p hq e htz hM hG hQ).trans
      (mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _))
  have ht₂ : t^2 = 1+S := Real.sq_sqrt (by positivity)
  have hv := hR G G⁻¹ (R z) D Γ J t (hG.trans hm) (hQ.trans hm)
    (hr.trans hb) (hΓ.trans hb) (hj.trans hb) ht' hd
  have hsum (i : Fin n) : D i + Γ i = chernSymbol q e z i := sub_add_cancel _ _
  simp only [hsum,ht₂] at hv
  have hy' := hy q hq z hz hc
  rw [← hs₁] at hy'
  exact combine_lower hv hy' (complexLaplacian_calabi_lower hp hq e htz)

variable [NeZero n] [ConnectedSpace X]

/-- A uniform elliptic differential inequality for the Calabi energy,
with one constant for all smooth solutions and every parameter. -/
theorem path_calabi_lower (hp : IsKahler p) (F : FunR) :
    ∃ A : ℝ, 0 < A ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 0 < k →
      ∀ (u : FunR) (q : ↥(closedForms n X)) (hq : IsKahler q), q = p + ddC n X u →
      (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
      ∀ x, -(A*(1+calabiFunction hp hq x)) ≤ complexLaplacian hq (calabiFunction hp hq) x := by
  obtain ⟨N,hN,h⟩ := path_equivalence hp F
  obtain ⟨s,e,K,hK,hc⟩ := exists_compact_chart_cover n X
  choose A hA hlow using fun i ↦ chart_calabi_lower hp F (e i) (hK i).1 (hK i).2 hN
  have hsum : 0 ≤ ∑ i ∈ s, A i := Finset.sum_nonneg fun i _ ↦ (hA i).le
  refine ⟨(∑ i ∈ s, A i)+1, by positivity, ?_⟩
  intro r hr k hk u q hq hu he x
  obtain ⟨i,hi,hx,hz⟩ := hc x
  have hl := hlow i r hr k hk q hq he ((e i).val x) (interior_subset hz) (by
    intro v
    have hcomp := (h r hr k hk u q hq hu he).2 (e i) _ ((e i).val.map_source hx) v
    exact ⟨(inv_mul_le_iff₀ hN).mpr hcomp.2,hcomp.1⟩)
  rw [(e i).val.left_inv hx] at hl
  have ha : A i ≤ ∑ j ∈ s, A j := Finset.single_le_sum (fun j _ ↦ (hA j).le) hi
  exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right
    (ha.trans (le_add_of_nonneg_right zero_le_one))
    (add_nonneg zero_le_one (calabiFunction_nonneg hp hq x)))) hl

end KAWA.Elliptic
