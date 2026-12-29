module

public import LeanGeometry.KahlerRicciFlow.DomainRealization
public import ComplexSymbol
public import CutoffError
import all LeanGeometry.KahlerRicciFlow.DomainRealization
import all LeanGeometry.KahlerRicciFlow.PotentialDomain
import all ChartSource

/-!
# The flat trace equation of an arbitrary zero-initial variation

On a real coordinate ball inside a measuring chart the graph controls
the source for the flat complex Laplacian. Only the suprema of the real
jets are used here. The Hölder bound for the source uses the recorded
complex Levi entries, with no assumption on Hölder regularity of the
full real Hessian.
-/

public section
namespace KAWA
open Set Filter Matrix LeanGeometry KAWA.Cutoff
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped Topology NNReal ENNReal ComplexOrder Matrix.Norms.Elementwise
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxSynthPendingDepth 3

variable {n : ℕ} {ι : Type*} [Fintype ι] {α : ℝ≥0}
local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "clip" => (projIcc (0 : ℝ) 1 zero_le_one)

local notation "loss(" L "," α ")" => (1 + (‖ContinuousLinearEquiv.toContinuousLinearMap L‖₊ ^ 2 + 1) ^ (((α) : ℝ)/2))
private theorem trace_holder (L : EU ≃L[ℝ] V) {c : ℝ≥0} (x : EU) (R : ℝ≥0)
    (g : ParabolicPoint EU → ℝ)
    (h : ∀ p ∈ cylinder x R 1, ‖g p‖ ≤ c)
    (hh : ∀ p q : ↥(cylinder x R 1),
      ‖(g p - g q) / (dist (L p.val.space) (L q.val.space) ^ 2 +
        |p.val.time - q.val.time|) ^ ((α : ℝ)/2)‖ ≤ c) :
    Controlled α (loss(L, α) * c) (cylinder x R 1) g := by
  rw [mul_comm]
  let C : ℝ≥0 := c * loss(L, α)
  have hc : (C : ℝ) = c * (1 + (‖L.toContinuousLinearMap‖ ^ 2 + 1) ^ ((α : ℝ)/2)) := by
    simp only [C,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one,NNReal.coe_pow,
      NNReal.coe_rpow,coe_nnNorm]
  constructor
  · intro p hp
    apply (h p hp).trans
    change (c : ℝ) ≤ C
    rw [hc,mul_add,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  intro p q
  by_cases h : p = q
  · subst q
    simp
  let D := dist (L p.val.space) (L q.val.space) ^ 2 + |p.val.time - q.val.time|
  have hd : 0 < D := by
    by_cases he : p.val.space = q.val.space
    · have hn : p.val.time ≠ q.val.time := by
        intro ht
        apply h
        apply Subtype.ext
        rw [← parabolicPoint_time_space p.val,← parabolicPoint_time_space q.val,ht,he]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (abs_pos.mpr (sub_ne_zero.mpr hn))
    exact add_pos_of_pos_of_nonneg (pow_pos (dist_pos.mpr (fun h ↦ he (L.injective h))) 2)
      (abs_nonneg _)
  have hv : ‖(g p - g q) / D ^ ((α : ℝ)/2)‖ ≤ c := hh p q
  rw [norm_div,Real.norm_of_nonneg (Real.rpow_pos_of_pos hd _).le] at hv
  have he : dist (g p) (g q) ≤ C * dist p q ^ (α : ℝ) := by
    rw [hc,mul_assoc,dist_eq_norm]
    refine ((div_le_iff₀ (Real.rpow_pos_of_pos hd _)).mp hv).trans ?_
    refine mul_le_mul_of_nonneg_left ((weight_le L α p q).trans ?_) c.coe_nonneg
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  rw [edist_dist,edist_dist]
  have ht := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg] at ht
  exact ht

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
local notation "D" => (potentialDomain s e K U (α : ℝ))
local notation "P" => ChartPoints s K

private theorem components_bound (u : ↥D) :
    ‖u.val.1‖ ≤ ‖u‖ ∧ ‖u.val.2.1‖ ≤ ‖u‖ ∧
    ‖u.val.2.2.1‖ ≤ ‖u‖ ∧ ‖u.val.2.2.2.1‖ ≤ ‖u‖ ∧
    ∀ j, ‖(u.val.2.2.2.2 j j).1‖ ≤ ‖u‖ := by
  have h1 : ‖u.val.2‖ ≤ ‖u‖ := le_max_right _ _
  have h2 : ‖u.val.2.2‖ ≤ ‖u‖ := (le_max_right _ _).trans h1
  have h3 : ‖u.val.2.2.2‖ ≤ ‖u‖ := (le_max_right _ _).trans h2
  have h4 : ‖u.val.2.2.2.2‖ ≤ ‖u‖ := (le_max_right _ _).trans h3
  refine ⟨le_max_left _ _,(le_max_left _ _).trans h1,(le_max_left _ _).trans h2,
    (le_max_left _ _).trans h3,fun j ↦ ?_⟩
  exact (le_max_left _ _).trans ((norm_le_pi_norm (u.val.2.2.2.2 j) j).trans
    ((norm_le_pi_norm _ j).trans h4))

private theorem trace_sub_bound {c a : ℝ} {b : Fin n → ℝ}
    (ha : ‖a‖ ≤ c) (hb : ∀ j, ‖b j‖ ≤ c) :
    ‖a - ∑ j, b j‖ ≤ (1 + (n : ℝ)) * c := by
  rw [add_mul,one_mul]
  refine (norm_sub_le _ _).trans (add_le_add ha ?_)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ ↦ hb j)).trans_eq ?_)
  simp

private theorem trace_delta_bound {c a a' d : ℝ} {b b' : Fin n → ℝ}
    (ha : ‖(a - a') / d‖ ≤ c) (hb : ∀ j, ‖(b j - b' j) / d‖ ≤ c) :
    ‖((a - ∑ j, b j) - (a' - ∑ j, b' j)) / d‖ ≤ (1 + (n : ℝ)) * c := by
  rw [sub_sub_sub_comm,sub_div,← Finset.sum_sub_distrib,Finset.sum_div]
  exact trace_sub_bound ha hb

private noncomputable def chartDefect (u : ↥D) (p : P) : ℝ :=
  u.val.2.1.val.1 ((e p.1).val.symm p.2.val.2,⟨p.2.val.1,p.2.property.1⟩) -
    ∑ j : Fin n, (u.val.2.2.2.2 j j).1.val.1 p

private theorem chartDefect_bounds (u : ↥D) :
    (∀ p, ‖chartDefect u p‖ ≤ (1 + (n : ℝ)) * ‖u‖) ∧
      ∀ (i : ↥s) (p q : ↥(J ×ˢ K i)), ‖(chartDefect u ⟨i,p⟩ - chartDefect u ⟨i,q⟩) /
        (dist p.val.2 q.val.2 ^ 2 + |p.val.1 - q.val.1|) ^ ((α : ℝ)/2)‖ ≤
        (1 + (n : ℝ)) * ‖u‖ := by
  have h := components_bound u
  have ht := (holderGraph.norm_le_iff u.val.2.1 (norm_nonneg u)).mp h.2.1
  have hh (j) := (holderGraph.norm_le_iff (u.val.2.2.2.2 j j).1 (norm_nonneg u)).mp
    (h.2.2.2.2 j)
  constructor
  · intro p
    exact trace_sub_bound (ht.1 _) (fun j ↦ (hh j).1 p)
  · intro i p q
    exact trace_delta_bound (ht.2 ⟨i,p,q⟩) (fun j ↦ (hh j).2 ⟨i,p,q⟩)

private theorem chartDefect_eq (L : EU ≃L[ℝ] V) (ho : ∀ i, IsOpen (U i))
    (hk : ∀ i, K i ⊆ U i) (u : ↥D) (i : ↥s) (t : ℝ) (z : EU)
    (ht : t ∈ J) (hz : L z ∈ K i) :
    let v := fun y ↦ potentialValue u ((e i).val.symm (L y),t)
    u.val.2.1.val.1 ((e i).val.symm (L z),clip t) -
      matrixLap (complexHeatMatrix L 1) (fderiv ℝ (fderiv ℝ v) z) =
        chartDefect u ⟨i,⟨(t,L z),ht,hz⟩⟩ := by
  intro v
  let a := fun x ↦ potentialValue u (x,t)
  let p : P := ⟨i,⟨(t,L z),ht,hz⟩⟩
  have he : v ∘ L.symm = a ∘ (e i).val.symm := by
    ext w
    simp only [v,a,Function.comp_apply,L.apply_symm_apply]
  have hj (j : Fin n) : (u.val.2.2.2.2 j j).1.val.1 p =
      (chartLevi a (e i) (L z) j j).re := (potentialEntry_spec ho hk p u j j).1
  rw [matrixLap_complexHeatMatrix,inv_one,one_mul,he,projIcc_of_mem _ ht]
  unfold chartDefect
  refine congrArg (_ - ·) ?_
  rw [Matrix.trace,Complex.re_sum]
  exact Finset.sum_congr rfl (fun j _ ↦ (hj j).symm)

private theorem trace_control (L : EU ≃L[ℝ] V) (i : ↥s) (u : ↥D) (x : EU) (R : ℝ≥0)
    (hm : MapsTo L (Metric.closedBall x (R : ℝ)) (K i)) (f : ℝ → EU → ℝ)
    (hf : ∀ t z, ∀ ht : t ∈ J, ∀ hz : L z ∈ K i, f t z =
        chartDefect u ⟨i,⟨(t,L z),ht,hz⟩⟩) :
    Controlled α (loss(L, α) * (1 + (n : ℝ≥0)) * ‖u‖₊) (cylinder x R 1)
      (fun p ↦ f p.time p.space) := by
  let Q := cylinder x R 1
  let a (w : ↥Q) : ↥(J ×ˢ K i) :=
    ⟨(w.val.time,L w.val.space),by simpa using w.property.1,hm w.property.2⟩
  have he (w : ↥Q) : f w.val.time w.val.space = chartDefect u ⟨i,a w⟩ :=
    hf _ _ (a w).property.1 (a w).property.2
  have hcoe (c : ℝ≥0) : (((1+(n : ℝ≥0)) * c : ℝ≥0) : ℝ) = (1 + (n : ℝ)) * c := by
    simp only [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one,NNReal.coe_natCast]
  have hc := hcoe ‖u‖₊
  rw [mul_assoc]
  refine trace_holder (α := α) L (c := (1 + (n : ℝ≥0)) * ‖u‖₊) x R
    (fun p ↦ f p.time p.space) ?_ ?_
  · intro p hp
    exact (congrArg norm (he ⟨p,hp⟩)).le.trans (((chartDefect_bounds u).1 _).trans_eq hc.symm)
  · intro p q
    have h := (chartDefect_bounds u).2 i (a p) (a q)
    have he' := congrArg₂ (fun x y : ℝ ↦
      ‖(x - y) / (dist (L p.val.space) (L q.val.space) ^ 2 +
        |p.val.time - q.val.time|) ^ ((α : ℝ)/2)‖) (he p) (he q)
    exact he'.le.trans (h.trans_eq hc.symm)

private theorem pull_norm (L : EU ≃L[ℝ] V) (a : V → ℝ) (z : EU) (ha : ContDiffAt ℝ 2 a (L z)) :
    ‖fderiv ℝ (a ∘ L) z‖ ≤ ‖L.toContinuousLinearMap‖ * ‖fderiv ℝ a (L z)‖ ∧
    ‖fderiv ℝ (fderiv ℝ (a ∘ L)) z‖ ≤
      ‖L.toContinuousLinearMap‖ ^ 2 * ‖fderiv ℝ (fderiv ℝ a) (L z)‖ := by
  constructor
  · rw [((ha.differentiableAt (by norm_num)).hasFDerivAt.comp z
      L.toContinuousLinearMap.hasFDerivAt).fderiv, mul_comm]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have h := L.iteratedFDerivWithin_comp_right a uniqueDiffOn_univ (mem_univ (L z)) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h
  have hh (v w : EU) : fderiv ℝ (fderiv ℝ (a ∘ L)) z v w =
      fderiv ℝ (fderiv ℝ a) (L z) (L v) (L w) := by
    have he := congrArg (fun B ↦ B ![v, w]) h
    simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_two_apply, ContinuousLinearEquiv.coe_coe,
      Matrix.cons_val_zero, Matrix.cons_val_one] using he
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [hh]
  let H := fderiv ℝ (fderiv ℝ a) (L z)
  calc
    _ ≤ ‖H (L v)‖ * ‖L w‖ := (H (L v)).le_opNorm _
    _ ≤ ‖H‖ * ‖L v‖ * ‖L w‖ :=
      mul_le_mul_of_nonneg_right (H.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖H‖ * (‖L.toContinuousLinearMap‖ * ‖v‖) *
        (‖L.toContinuousLinearMap‖ * ‖w‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (L.toContinuousLinearMap.le_opNorm _)
        (norm_nonneg _)) (L.toContinuousLinearMap.le_opNorm _) (norm_nonneg _) (by positivity)
    _ = _ := by dsimp only [H]; ring

private theorem chartJet_bounds (ho : ∀ i, IsOpen (U i)) (u : ↥D) (i : ↥s)
    (t : ↥J) (z : V) (hz : z ∈ U i) :
    let a := (fun y ↦ potentialValue u (y,t.val)) ∘ (e i).val.symm
    ContDiffAt ℝ 2 a z ∧ ‖fderiv ℝ a z‖ ≤ ‖u‖ ∧ ‖fderiv ℝ (fderiv ℝ a) z‖ ≤ ‖u‖ := by
  intro a
  let b := jetSlice u.val.2.2.1 i t
  let c := jetSlice u.val.2.2.2.1 i t
  have h₁ (y : V) (hy : y ∈ U i) : HasFDerivAt a (b y) y := by
    dsimp only [a,potentialValue,Function.comp_def]
    rw [projIcc_of_mem _ t.property]
    exact (u.property.2.1 i t y hy).1
  have h₂ : HasFDerivAt b (c z) z := (u.property.2.1 i t z hz).2
  have he : fderiv ℝ a =ᶠ[𝓝 z] b :=
    ((ho i).eventually_mem hz).mono fun y hy ↦ (h₁ y hy).fderiv
  have h := components_bound u
  refine ⟨(spatial_spec ho u i t z hz).1,?_,?_⟩
  · rw [he.self_of_nhds,show b z = u.val.2.2.1 ⟨i,t,⟨z,hz⟩⟩ from jetSlice_mem _ _ _ _ hz]
    exact (u.val.2.2.1.norm_coe_le_norm _).trans h.2.2.1
  · have hc : fderiv ℝ (fderiv ℝ a) z = u.val.2.2.2.1 ⟨i,t,⟨z,hz⟩⟩ :=
      ((he.fderiv_eq (𝕜 := ℝ)).trans h₂.fderiv).trans (jetSlice_mem _ _ _ _ hz)
    exact (congrArg norm hc).le.trans ((u.val.2.2.2.1.norm_coe_le_norm _).trans h.2.2.2.1)

/-- All graph variations satisfy a flat heat equation with a controlled
source on every closed coordinate ball measured by the graph. The constant
is independent of the variation and both time endpoints are included. -/
theorem exists_chart_trace (L : EU ≃L[ℝ] V) (ho : ∀ i, IsOpen (U i))
    (hk : ∀ i, K i ⊆ U i) (i : ↥s) (x₀ : EU) (R : ℝ≥0)
    (hm : MapsTo L (Metric.closedBall x₀ (R : ℝ)) (K i)) :
    ∃ M : ℝ≥0, ∀ u : ↥D,
      let v := fun t z ↦ potentialValue u ((e i).val.symm (L z),t)
      v 0 = 0 ∧ ∃ f : ℝ → EU → ℝ, Controlled α (M * ‖u‖₊)
        (cylinder x₀ R 1) (fun p ↦ f p.time p.space) ∧
        ∀ p ∈ cylinder x₀ R 1,
          let b := matrixLap (complexHeatMatrix L 1)
            (fderiv ℝ (fderiv ℝ (v p.time)) p.space) + f p.time p.space
          ContDiffAt ℝ 2 (v p.time) p.space ∧
          HasDerivWithinAt (fun r ↦ v r p.space) b J p.time ∧
          ‖v p.time p.space‖ ≤ ↑(M * ‖u‖₊) ∧
          ‖fderiv ℝ (v p.time) p.space‖ ≤ ↑(M * ‖u‖₊) ∧
          ‖fderiv ℝ (fderiv ℝ (v p.time)) p.space‖ ≤ ↑(M * ‖u‖₊) ∧
          ‖b‖ ≤ ↑(M * ‖u‖₊) := by

  let a := ‖L.toContinuousLinearMap‖₊
  let C := loss(L, α) * (1 + (n : ℝ≥0))
  let M := max C (max 1 (max a (a ^ 2)))
  have hm₀ : 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hm₁ : a ≤ M := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hm₂ : a ^ 2 ≤ M := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨M,?_⟩
  intro u v
  let d := fun t z ↦ u.val.2.1.val.1 ((e i).val.symm (L z),clip t)
  let Δ := fun t z ↦ matrixLap (complexHeatMatrix L 1) (fderiv ℝ (fderiv ℝ (v t)) z)
  let f := fun t z ↦ d t z - Δ t z
  refine ⟨funext fun z ↦ (u.property.1 ((e i).val.symm (L z))).1,f,?_,?_⟩
  · have h := trace_control L i u x₀ R hm f (chartDefect_eq L ho hk u i)
    exact h.mono Subset.rfl (mul_le_mul_of_nonneg_right (le_max_left C _) (zero_le : 0 ≤ ‖u‖₊))
  intro p hp b
  have ht : p.time ∈ J := by simpa using hp.1
  have hz := hk i (hm hp.2)
  have hb : b = d p.time p.space := by
    change Δ p.time p.space + (d p.time p.space - Δ p.time p.space) = _
    abel
  let B := M * ‖u‖₊
  have h₀ : ‖u‖ ≤ (B : ℝ) := NNReal.coe_le_coe.mpr (le_mul_of_one_le_left (zero_le : 0 ≤ ‖u‖₊) hm₀)
  have h₁ : ‖L.toContinuousLinearMap‖ * ‖u‖ ≤ (B : ℝ) :=
    NNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hm₁ (zero_le : 0 ≤ ‖u‖₊))
  have h₂ : ‖L.toContinuousLinearMap‖ ^ 2 * ‖u‖ ≤ (B : ℝ) := by
    have he (c d : ℝ≥0) : ((c ^ 2 * d : ℝ≥0) : ℝ) = (c : ℝ) ^ 2 * d := by
      rw [NNReal.coe_mul,NNReal.coe_pow]
    exact (he a ‖u‖₊).symm.le.trans
      (NNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hm₂ zero_le))
  let w := (fun y ↦ potentialValue u (y,p.time)) ∘ (e i).val.symm
  have h := chartJet_bounds ho u i ⟨p.time,ht⟩ (L p.space) hz
  have hg := pull_norm L w p.space h.1
  have huv := components_bound u
  refine ⟨h.1.comp p.space L.contDiff.contDiffAt,?_,?_,?_,?_,?_⟩
  · have hd : HasDerivWithinAt (fun r ↦ v r p.space) (d p.time p.space) J p.time := by
      unfold d
      rw [projIcc_of_mem _ ht]
      exact (u.property.1 _).2 ⟨p.time,ht⟩
    exact hb.symm ▸ hd
  · exact (u.val.1.norm_coe_le_norm _).trans (huv.1.trans h₀)
  · exact hg.1.trans ((mul_le_mul_of_nonneg_left h.2.1 (norm_nonneg _)).trans h₁)
  · exact hg.2.trans ((mul_le_mul_of_nonneg_left h.2.2 (sq_nonneg _)).trans h₂)
  · have ht' := (holderGraph.norm_le_iff u.val.2.1 (norm_nonneg u)).mp huv.2.1
    exact (congrArg norm hb).le.trans ((ht'.1 _).trans h₀)

end KAWA
