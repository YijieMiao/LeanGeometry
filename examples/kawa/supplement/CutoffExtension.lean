module

public import LiftCriterion
public import JetPacking
public import JetReal
public import JetGlobal
public import JetTime

/-!
# A bounded realization of spatially localized parabolic potentials
-/

public section
noncomputable section
namespace KAWA
open Set Filter Cutoff LeanGeometry
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal Matrix.Norms.Elementwise Topology Manifold ContDiff Classical

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 4800000

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {S : ℝ} {w : ℝ → ↥(closedForms n X)} {s : Finset X}
  {K U : X → Set (Fin n → ℂ)} {e : X → Chart n X} {α : ℝ≥0}

local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "G" => (chartForcing s e K (α : ℝ))


variable [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ,(Fin n → ℂ)) ω X]
local notation "D" => (potentialDomain s e K U (α : ℝ))
local notation "P" => ChartPoints s K
local notation "π" => (chartPoint (s := s) (K := K) e)

/-- On a precompact measuring atlas, the extension premise of the
linear heat criterion follows from estimates on scalar functions alone. -/
theorem exists_cutoff_extension (L : EU ≃L[ℝ] V)
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < α) (hl : α < 1) :
    ∀ (a : Chart n X) (z : EU) (r b τ : ℝ≥0),
      0 < r → r < b → b ≤ 1 → 0 < τ → τ ≤ 1 →
      MapsTo L (Metric.closedBall z (b : ℝ)) a.val.target →
      ∀ χ : EU → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Metric.ball z (r : ℝ) →
      ∀ H B : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ F : ℝ≥0, ∀ u : ℝ → EU → ℝ, u 0 = 0 →
        IsParabolicC2On (cylinder z b τ) u →
        eParabolicC2HolderGaugeOn α (cylinder z b τ) u ≤ ↑(H * F) →
        Controlled α (B * F) (cylinder z r τ) (lower u) →
        ∃ v : ↥D, ‖v‖ ≤ C * F ∧
        (∀ t ∈ Icc (0 : ℝ) (↑(τ/2 : ℝ≥0) : ℝ), ∀ x ∈ a.val.source,
          potentialValue v (x,t) = χ (L.symm (a.val x)) * u t (L.symm (a.val x))) ∧
        ∀ t ∈ Icc (0 : ℝ) (↑(τ/2 : ℝ≥0) : ℝ), ∀ x ∉ a.val.source, potentialValue v (x,t) = 0 := by
  intro a z r b τ hr hrb hb hτ hτ1 hm χ hχ hs H B
  have hmap : MapsTo L (Metric.closedBall z (r : ℝ)) a.val.target :=
    hm.mono_left (Metric.closedBall_subset_closedBall (show (r : ℝ) ≤ b from hrb.le))
  choose A hA hreal using fun i : ↥s ↦ exists_cutoff_real_jets L z r a (e i)
    (hU i).2.2.2 (hU i).2.2.1 hmap hχ hs ha
  choose M hlev using fun i : ↥s ↦ exists_cutoff_global_bound L z r a (e i)
    (hK i).1 (hK i).2 hmap (hχ.of_le (m := 3) (by simp)) hs hl.le
  obtain ⟨σ,hσ,hid,hL,C,hC,htime⟩ :=
    exists_cutoff_time_forcing L s hK ha hl a z r b τ hr hrb hb hτ hτ1 hm χ hχ hs H B
  let R := ∑ i, A i
  let N := ∑ i, M i
  have hr0 : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ hA i
  let D₀ := (H : ℝ) + B
  refine ⟨max C (max (R * D₀) ((N : ℝ) * D₀)), hC.trans (le_max_left _ _),?_⟩
  intro F u hz hu hg hd
  let v := fun (t : ℝ) (x : X) ↦ if x ∈ a.val.source then
    χ (L.symm (a.val x)) * u t (L.symm (a.val x)) else 0
  have hi (t) (_ : t ∈ Icc (0 : ℝ) (τ : ℝ)) (x) (hx : x ∈ a.val.source) :
      v t x = χ (L.symm (a.val x)) * u t (L.symm (a.val x)) := ite_eq_left hx
  have he (t) (_ : t ∈ Icc (0 : ℝ) (τ : ℝ)) (x) (hx : x ∉ a.val.source) :
      v t x = 0 := ite_eq_right hx
  have hz' (x : X) : v (σ 0) x = 0 := by
    have ez : σ 0 = 0 := hid (left_mem_Icc.mpr (τ/2 : ℝ≥0).coe_nonneg)
    simp [v,ez,hz]
  obtain ⟨g,hg',ht⟩ := htime F u hz hu hg hd v hi he
  have hsub := cylinder_mono (x := z) hrb.le (le_refl τ)
  have hu' : IsParabolicC2On (cylinder z r τ) u :=
    ⟨fun p hp ↦ hu.1 p (hsub hp),fun p hp ↦ hu.2 p (hsub hp)⟩
  have hg0 := (eParabolicC2HolderGaugeOn_mono hsub α u).trans hg
  let Y := H*F + B*F
  have hY : (Y : ℝ) = D₀ * F := by simp [Y,D₀,add_mul]
  have hma (i : ↥s) : A i ≤ R :=
    Finset.single_le_sum (f := A) (fun j _ ↦ hA j) (Finset.mem_univ i)
  have hmm (i : ↥s) : M i ≤ N :=
    Finset.single_le_sum (f := M) (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  have hrj (i : ↥s) := hreal i τ hτ1 (H*F) (B*F) u hu' hg0 hd v hi he
  have hlj (i : ↥s) := hlev i τ hτ1 (H*F) (B*F) u hu' hg0 hd v hi he
  refine (exists_graph_of_jets (s := s) (K := K) (e := e) (U := U) (α := α) hc (fun i ↦ (hU i).1) (fun i ↦ (hU i).2.1)
    hσ hL (B := R * Y) (C := N * Y) (mul_nonneg hr0 Y.coe_nonneg)
    v hz' g ht ?_ ?_).elim fun w hw ↦ ?_
  · intro i
    refine ⟨(hrj i).1,(hrj i).2.1,(hrj i).2.2.1,fun p hp ↦ ?_⟩
    have hy : A i * ((↑(H*F) : ℝ) + ↑(B*F)) ≤ R * Y :=
      mul_le_mul_of_nonneg_right (hma i) Y.coe_nonneg
    exact ⟨((hrj i).2.2.2 p hp).1.trans hy,((hrj i).2.2.2 p hp).2.trans hy⟩
  · exact fun i ↦ (hlj i).mono (Subset.refl _) (mul_le_mul_of_nonneg_right (hmm i) zero_le)
  refine ⟨w,hw.1.trans ?_,?_⟩
  · rw [NNReal.coe_mul,hY,← mul_assoc,← mul_assoc,
      max_mul_of_nonneg _ _ F.coe_nonneg,max_mul_of_nonneg _ _ F.coe_nonneg]
    exact max_le_max hg' le_rfl
  have hδ : (↑(τ/2 : ℝ≥0) : ℝ) ≤ 1 :=
    show (τ/2 : ℝ≥0) ≤ 1 from (half_le_self zero_le).trans hτ1
  have hw' (t : ℝ) (ht : t ∈ Icc 0 (↑(τ/2 : ℝ≥0) : ℝ)) (x : X) :
      potentialValue w (x,t) = v t x :=
    (hw.2 t ⟨ht.1,ht.2.trans hδ⟩ x).trans (congrArg (fun s ↦ v s x) (hid ht))
  exact ⟨fun t ht x hx ↦ (hw' t ht x).trans (ite_eq_left hx),
    fun t ht x hx ↦ (hw' t ht x).trans (ite_eq_right hx)⟩

end KAWA
