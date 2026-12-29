module

public import LeanGeometry.KahlerRicciFlow.DomainRealization
public import JetTransfer
import all LeanGeometry.KahlerRicciFlow.PotentialDomain

/-!
# Packing a supported function into the closed parabolic graph
-/
public section
noncomputable section
namespace KAWA.Cutoff
open Set Filter LeanGeometry
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal Matrix.Norms.Elementwise Topology Manifold ContDiff BoundedContinuousFunction

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1300000

variable {n : ℕ} {X : Type*} {s : Finset X}
    {K U : X → Set (Fin n → ℂ)} {α τ : ℝ≥0}
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "P" => ChartPoints s K
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "H" => (chartPieces s K (α : ℝ))
local notation "D₁" => (V →L[ℝ] ℝ)
local notation "D₂" => (V →L[ℝ] D₁)

private theorem pack_scalar {C : ℝ≥0} {σ : ℝ → ℝ}
    (hm : MapsTo σ J (Icc 0 (τ : ℝ))) (hl : LipschitzWith 1 σ)
    (f : ↥s → ParabolicPoint V → ℝ)
    (hf : ∀ i : ↥s, Controlled α C (parabolicCylinder (Icc 0 (τ : ℝ)) (K i)) (f i)) :
    ∃ u : ↥H, ‖u‖ ≤ C ∧ ∀ p : P,
      u.val.1 p = f p.1 (parabolicPoint (σ p.2.val.1) p.2.val.2) := by
  let g := fun p : P ↦ f p.1 (parabolicPoint (σ p.2.val.1) p.2.val.2)
  have h (p : P) : ‖g p‖ ≤ C := (hf p.1).1 (parabolicPoint (σ p.2.val.1) p.2.val.2) ⟨hm p.2.property.1,p.2.property.2⟩
  have hd (i : ↥s) (p q : ↥(J ×ˢ K i)) :
      ‖(g ⟨i,p⟩ - g ⟨i,q⟩) / (dist p.val.2 q.val.2 ^ 2 +
        |p.val.1 - q.val.1|) ^ ((α : ℝ)/2)‖ ≤ C := by
    let a := parabolicPoint (σ p.val.1) p.val.2
    let b := parabolicPoint (σ q.val.1) q.val.2
    let d := dist p.val.2 q.val.2 ^ 2 + |p.val.1 - q.val.1|
    have hn : 0 ≤ d := by unfold d; positivity
    have hp : a ∈ parabolicCylinder (Icc 0 (τ : ℝ)) (K i) := ⟨hm p.property.1,p.property.2⟩
    have hq : b ∈ parabolicCylinder (Icc 0 (τ : ℝ)) (K i) := ⟨hm q.property.1,q.property.2⟩
    have hh := (HolderWith.restrict_iff.mp (hf i).2).dist_le hp hq
    have hb : dist a b ≤ Real.sqrt d := by
      rw [show dist a b = _ from dist_parabolicPoint _ _ _ _, ← Real.sqrt_eq_rpow]
      have ht := hl.dist_le_mul p.val.1 q.val.1
      rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq] at ht
      exact max_le (Real.sqrt_le_sqrt (ht.trans (le_add_of_nonneg_left (sq_nonneg _))))
        (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (abs_nonneg _)))
    have he : dist a b ^ (α : ℝ) ≤ d ^ ((α : ℝ)/2) := by
      refine (Real.rpow_le_rpow dist_nonneg hb α.coe_nonneg).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn]
      congr 1
      ring
    change ‖(f i a - f i b) / d ^ ((α : ℝ)/2)‖ ≤ C
    rw [norm_div,Real.norm_of_nonneg (Real.rpow_nonneg hn _)]
    rcases (Real.rpow_nonneg hn ((α : ℝ)/2)).eq_or_lt with hz|hz
    · rw [← hz, div_zero]
      exact C.coe_nonneg
    rw [div_le_iff₀ hz, ← dist_eq_norm]
    exact hh.trans (mul_le_mul_of_nonneg_left he C.coe_nonneg)
  unfold chartPieces
  obtain ⟨u, hu⟩ := holderGraph.exists_of_bound
    (a := fun q : Σ i : ↥s, ↥(J ×ˢ K i) × ↥(J ×ˢ K i) ↦ (⟨q.1,q.2.1⟩ : P))
    (b := fun q ↦ (⟨q.1,q.2.2⟩ : P))
    (d := fun q ↦ (dist q.2.1.val.2 q.2.2.val.2 ^ 2 +
      |q.2.1.val.1 - q.2.2.val.1|) ^ ((α : ℝ)/2))
    g h (fun q ↦ hd q.1 q.2.1 q.2.2)
  refine ⟨u,(holderGraph.norm_le_iff u C.coe_nonneg).mpr ⟨?_,?_⟩,hu⟩
  · exact fun p ↦ (congrArg norm (hu p)).le.trans (h p)
  · rintro ⟨i,p,q⟩
    rw [hu,hu]
    exact hd i p q


private theorem pack_matrices {C : ℝ≥0} {σ : ℝ → ℝ}
    (hm : MapsTo σ J (Icc 0 (τ : ℝ))) (hl : LipschitzWith 1 σ)
    (f : ↥s → ParabolicPoint V → M)
    (hf : ∀ i : ↥s, Controlled α C (parabolicCylinder (Icc 0 (τ : ℝ)) (K i)) (f i)) :
    ∃ u : Fin n → Fin n → ↥H × ↥H, ‖u‖ ≤ C ∧ ∀ (p : P) i j,
      let z := f p.1 (parabolicPoint (σ p.2.val.1) p.2.val.2) i j
      (u i j).1.val.1 p = z.re ∧ (u i j).2.val.1 p = z.im := by
  have h (T : ℂ →L[ℝ] ℝ) (ht : ∀ z, ‖T z‖ ≤ ‖z‖) (i j : Fin n) :
      ∃ u : ↥H, ‖u‖ ≤ C ∧ ∀ p : P,
        u.val.1 p = T (f p.1 (parabolicPoint (σ p.2.val.1) p.2.val.2) i j) := by
    apply pack_scalar hm hl (fun k p ↦ T (f k p i j))
    let L : M →L[ℝ] ℝ := T.comp ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin n ↦ ℂ) j).comp (ContinuousLinearMap.proj i))
    have hb : LipschitzWith 1 L := LipschitzWith.of_dist_le_mul fun A B ↦ by
      rw [dist_eq_norm, ← map_sub,dist_eq_norm]
      rw [NNReal.coe_one,one_mul]
      exact (ht _).trans (Matrix.norm_apply_le_norm (A - B))
    intro k
    refine ⟨fun p hp ↦ (ht _).trans ((Matrix.norm_apply_le_norm _).trans ((hf k).1 p hp)), ?_⟩
    have h' := hb.holderWith.comp (hf k).2
    rw [one_mul,NNReal.coe_one,NNReal.rpow_one,one_mul] at h'
    exact h'
  choose a ha ga using h Complex.reCLM (fun z ↦ by
    change ‖z.re‖ ≤ ‖z‖
    rw [Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _)
  choose b hb gb using h Complex.imCLM (fun z ↦ by
    change ‖z.im‖ ≤ ‖z‖
    rw [Real.norm_eq_abs]
    exact Complex.abs_im_le_norm _)
  exact ⟨fun i j ↦ (a i j,b i j),
    (pi_norm_le_iff_of_nonneg C.coe_nonneg).mpr fun i ↦
      (pi_norm_le_iff_of_nonneg C.coe_nonneg).mpr fun j ↦ max_le (ha i j) (hb i j),
    fun p i j ↦ ⟨ga i j p,gb i j p⟩⟩

private theorem pack_spatial {F : Type*} [NormedAddCommGroup F] {B : ℝ}
    {σ : ℝ → ℝ} (hm : MapsTo σ J (Icc 0 (τ : ℝ))) (hl : LipschitzWith 1 σ)
    (hB : 0 ≤ B) (f : ↥s → ℝ × V → F)
    (hf : ∀ i : ↥s, ContinuousOn (f i) (Icc 0 (τ : ℝ) ×ˢ closure (U i)))
    (hb : ∀ i : ↥s, ∀ p ∈ Icc 0 (τ : ℝ) ×ˢ closure (U i), ‖f i p‖ ≤ B) :
    ∃ u : JetField s U F, ‖u‖ ≤ B ∧ ∀ (i : ↥s) (t : ↥J) z, z ∈ U i →
      jetSlice u i t z = f i (σ t.val,z) := by
  let g := fun p : JetPoints s U ↦ f p.1 (σ p.2.1.val,p.2.2.val)
  have h (p : JetPoints s U) : ‖g p‖ ≤ B :=
    hb p.1 _ ⟨hm p.2.1.property,subset_closure p.2.2.property⟩
  have hg : Continuous g := by
    apply continuous_sigma_iff.mpr
    intro i
    exact (hf i).comp_continuous
      ((hl.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun p ↦ ⟨hm p.1.property,subset_closure p.2.property⟩)
  let u := BoundedContinuousFunction.ofNormedAddCommGroup g hg B h
  exact ⟨u,BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hg hB h,
    fun i t z hz ↦ jetSlice_mem u i t z hz⟩

variable [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] {e : X → Chart n X}
local notation "G" => (chartForcing s e K (α : ℝ))
local notation "D" => (potentialDomain s e K U (α : ℝ))

private theorem pack_value
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (v : ℝ → X → ℝ) (hz : ∀ x, v 0 x = 0) (g : ↥G)
    (ht : ∀ x, ∀ t : ↥J, HasDerivWithinAt (fun r ↦ v r x) (g.val.1 (x,t)) J t.val)
    (hs : ∀ i : ↥s, ∀ t : ↥J, ∀ z ∈ K i, ContinuousAt (v t.val ∘ (e i).val.symm) z) :
    ∃ u : (X × ↥J) →ᵇ ℝ, ‖u‖ ≤ ‖g‖ ∧ ∀ p, u p = v p.2.val p.1 := by
  have h (x : X) : LipschitzWith ‖g‖₊ (fun t : ↥J ↦ v t.val x) := by
    have hb := ((holderGraph.norm_le_iff g (norm_nonneg g)).mp le_rfl).1
    have hl : LipschitzOnWith ‖g‖₊ (fun r ↦ v r x) J :=
      (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (f' := fun t ↦ g.val.1 (x,projIcc 0 1 zero_le_one t))
        (fun t ht' ↦ by rw [projIcc_of_mem _ ht']; exact ht x ⟨t,ht'⟩) (fun t _ ↦ hb _)
    exact fun a b ↦ hl a.property b.property
  let f := fun p : X × ↥J ↦ v p.2.val p.1
  have hu : Continuous f := by
    apply continuous_prod_of_continuous_lipschitzWith' _ ‖g‖₊ h
    intro t
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨i,hi,hx,hk⟩ := hc x
    refine ((hs ⟨i,hi⟩ t _ (interior_subset hk)).comp
      ((e i).val.continuousAt hx)).congr ?_
    filter_upwards [(e i).val.open_source.mem_nhds hx] with y hy
    exact congrArg (v t.val) ((e i).val.left_inv hy)
  have hb (p) : ‖f p‖ ≤ ‖g‖ := by
    have hh := (h p.1).dist_le_mul p.2 ⟨0,le_rfl,zero_le_one⟩
    change dist (f p) (v 0 p.1) ≤ ‖g‖ * dist p.2.val (0 : ℝ) at hh
    rw [hz,dist_zero_right,dist_zero_right,Real.norm_of_nonneg p.2.property.1] at hh
    exact hh.trans (mul_le_of_le_one_right (norm_nonneg _) p.2.property.2)
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup f hu ‖g‖ hb,
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hu (norm_nonneg _) hb,fun _ ↦ rfl⟩

/-- Realize the common zero-initial function and all its actual derivatives in
the graph. The time reparametrization need only be nonexpanding. -/
theorem exists_graph_of_jets
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    {σ : ℝ → ℝ} (hm : MapsTo σ J (Icc 0 (τ : ℝ))) (hl : LipschitzWith 1 σ)
    {B : ℝ} {C : ℝ≥0} (hB : 0 ≤ B)
    (v : ℝ → X → ℝ) (hz : ∀ x, v (σ 0) x = 0) (g : ↥G)
    (ht : ∀ x, ∀ t : ↥J, HasDerivWithinAt (fun r ↦ v (σ r) x) (g.val.1 (x,t)) J t.val)
    (hs : ∀ i : ↥s,
      let f := fun t ↦ v t ∘ (e i).val.symm
      let Q := Icc 0 (τ : ℝ) ×ˢ closure (U i)
      (∀ p ∈ Q, ContDiffAt ℝ 2 (f p.1) p.2) ∧
      ContinuousOn (fun p ↦ fderiv ℝ (f p.1) p.2) Q ∧
      ContinuousOn (fun p ↦ fderiv ℝ (fderiv ℝ (f p.1)) p.2) Q ∧
      ∀ p ∈ Q, ‖fderiv ℝ (f p.1) p.2‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ (f p.1)) p.2‖ ≤ B)
    (ha : ∀ i : ↥s, Controlled α C (parabolicCylinder (Icc 0 (τ : ℝ)) (K i))
      (fun p ↦ chartLevi (v p.time) (e i) p.space)) :
    ∃ u : ↥D, ‖u‖ ≤ max ‖g‖ (max B C) ∧
      ∀ t ∈ J, ∀ x, potentialValue u (x,t) = v (σ t) x := by
  let f := fun (i : ↥s) (t : ℝ) ↦ v t ∘ (e i).val.symm
  refine (pack_value (s := s) (e := e) (K := K) (α := α) hc (fun t ↦ v (σ t)) hz g ht fun i t z h ↦
    ((hs i).1 (σ t.val,z) ⟨hm t.property,subset_closure (hk i h)⟩).continuousAt).elim fun w hw' ↦ ?_
  have hw := hw'.1
  have ew := hw'.2
  refine (pack_spatial (s := s) (U := U) hm hl hB
    (fun i p ↦ fderiv ℝ (f i p.1) p.2) (fun i ↦ (hs i).2.1)
    (fun i p h ↦ ((hs i).2.2.2 p h).1)).elim fun b hb' ↦ ?_
  have hb := hb'.1
  have eb := hb'.2
  refine (pack_spatial (s := s) (U := U) hm hl hB
    (fun i p ↦ fderiv ℝ (fderiv ℝ (f i p.1)) p.2) (fun i ↦ (hs i).2.2.1)
    (fun i p h ↦ ((hs i).2.2.2 p h).2)).elim fun c hc' ↦ ?_
  have hd := hc'.1
  have ec := hc'.2
  refine (pack_matrices (n := n) (s := s) (K := K) (α := α) (C := C) hm hl
    (fun i p ↦ chartLevi (v p.time) (e i) p.space) ha).elim fun m hm' ↦ ?_
  have hM := hm'.1
  have em := hm'.2
  let q : PotentialData s e K U (α : ℝ) := (w,g,b,c,m)
  have eq (t : ℝ) (h : t ∈ J) (x : X) : w (x,projIcc 0 1 zero_le_one t) = v (σ t) x := by
    rw [ew,projIcc_of_mem _ h]

  have hq : q ∈ D := by
    refine ⟨fun x ↦ ⟨(eq 0 (left_mem_Icc.mpr zero_le_one) x).trans (hz x),fun t ↦ ?_⟩,
      fun i t z h ↦ ?_,fun p i j ↦ ?_⟩
    · exact (ht x t).congr (fun r hr ↦ eq r hr x) (eq t.val t.property x)
    · have hreg := (hs i).1 (σ t.val,z) ⟨hm t.property,subset_closure h⟩
      change HasFDerivAt (fun y ↦ w ((e i).val.symm y,t)) (jetSlice b i t z) z ∧
        HasFDerivAt (jetSlice b i t) (jetSlice c i t z) z
      rw [eb i t z h,ec i t z h]
      have eqw : (fun y ↦ w ((e i).val.symm y,t)) = f i (σ t.val) :=
        funext fun y ↦ ew _
      rw [eqw]
      refine ⟨(hreg.differentiableAt (by norm_num)).hasFDerivAt,?_⟩
      have hder : ContDiffAt ℝ 1 (fderiv ℝ (f i (σ t.val))) z :=
        hreg.fderiv_right (by norm_num)
      refine (hder.differentiableAt one_ne_zero).hasFDerivAt.congr_of_eventuallyEq ?_
      exact ((ho i).eventually_mem h).mono fun y hy ↦ eb i t y hy
    · dsimp only [q]
      rw [ec _ _ _ (hk _ p.2.property.2)]
      exact em p i j
  refine ⟨⟨q,hq⟩,?_,eq⟩
  change max ‖w‖ (max ‖g‖ (max ‖b‖ (max ‖c‖ ‖m‖))) ≤ _
  exact max_le (hw.trans (le_max_left _ _))
    (max_le (le_max_left _ _) (le_trans (max_le (hb.trans (le_max_left _ _))
      (max_le_max hd hM)) (le_max_right _ _)))

end KAWA.Cutoff
