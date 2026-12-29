module

public import OpenCoefficient
public import UniformFreezeCompact
import all FreezeInteriorLocal
import all JetTransfer
import all LeanGeometry.KahlerRicciFlow.FlowClass
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Abel

/-!
# Hölder control of the forcing introduced by the initial metric

For Tosatti, KAWA, Theorem 3.11, p. 23, subtract the time-independent
initial metric on the coordinate ball. The resulting right side contains
the contraction of its full real Hessian against the time-dependent real
principal matrix. We control that term uniformly on every subcylinder
from a compact coefficient range, a uniform parabolic Lipschitz bound
and smoothness of the initial metric on the closed spatial ball.
-/

public section
noncomputable section
namespace KAWA.OpenDomain
open Matrix Complex Set Filter KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1024
variable {n : ℕ} {ι : Type*} [Fintype ι]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α R₀ R T C : ℝ≥0}
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => Matrix ι ι ℝ

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem controlled_lip (ha : α ≤ 1) {S : Set (ParabolicPoint E)}
    {f : ParabolicPoint E → F} {B D : ℝ≥0} (hb : ∀ p ∈ S, ‖f p‖ ≤ B)
    (hl : LipschitzOnWith D f S) : Controlled α (max (2 * B) D) S f := by
  let w := S.domRestrict f
  have hz : HolderWith (2 * B) 0 w := holderWith_zero_of_norm_le (fun p ↦ hb p p.2)
  have hD : LipschitzWith D w := by
    exact LipschitzWith.of_dist_le_mul fun p q ↦ hl.dist_le_mul p p.2 q q.2
  refine ⟨fun p hp ↦ (hb p hp).trans (NNReal.coe_le_coe.mpr ?_),?_⟩
  · exact (show B ≤ 2 * B by rw [two_mul]; exact le_add_right le_rfl).trans (le_max_left _ _)
  exact hz.of_le_of_le hD.holderWith (by positivity) ha

private theorem spatial_control [ProperSpace E] (ha : α ≤ 1)
    (o : E) (r : ℝ) {g : E → F} (hg : ContDiffOn ℝ 1 g (Metric.closedBall o r)) :
    ∃ B : ℝ≥0, ∀ S : Set (ParabolicPoint E), (∀ p ∈ S, p.space ∈ Metric.closedBall o r) →
      Controlled α B S (fun p ↦ g p.space) := by
  obtain ⟨D,hD⟩ := hg.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall o r) (isCompact_closedBall _ _)
  obtain ⟨b,hb⟩ := (isCompact_closedBall o r).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max (2 * b.toNNReal) D,?_⟩
  intro S hs
  refine controlled_lip ha (fun p h ↦ (hb _ (hs p h)).trans (Real.le_coe_toNNReal b)) ?_
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun p hp q hq ↦ ?_
  exact (hD.dist_le_mul _ (hs p hp) _ (hs q hq)).trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) D.coe_nonneg)

private theorem principal_control (K : Set M) (hc : IsCompact K) (D : ℝ≥0) (ha : α ≤ 1) :
    ∃ B : ℝ≥0, ∀ (S : Set (ParabolicPoint EU)) (A : ParabolicPoint EU → M),
      MapsTo A S K → (∀ i j, LipschitzOnWith D (fun p ↦ A p i j) S) →
      ∀ i j, Controlled α B S (fun p ↦ A p i j) := by
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨max (2 * b.toNNReal) D,?_⟩
  intro S A hA hD i j
  exact controlled_lip ha (fun p h ↦ (Matrix.norm_apply_le_norm _).trans
    ((hb _ (hA h)).trans (Real.le_coe_toNNReal b))) (hD i j)

/-- A single parabolic Hölder bound controls the initial lower jets, the
initial Hessian and its contraction against the moving coefficients on
every subset with spatial projection inside the given closed ball. -/
theorem initial_control (K : Set M) (hc : IsCompact K) (D : ℝ≥0) (ha : α ≤ 1)
    (o : EU) (r : ℝ) (g : EU → F) (hg : ∀ x ∈ Metric.closedBall o r, ContDiffAt ℝ 3 g x) :
    ∃ B : ℝ≥0, ∀ (S : Set (ParabolicPoint EU)), (∀ p ∈ S, p.space ∈ Metric.closedBall o r) →
      ∀ (A : ParabolicPoint EU → M), MapsTo A S K →
      (∀ i j, LipschitzOnWith D (fun p ↦ A p i j) S) →
      Controlled α B S (lower (fun _ ↦ g)) ∧
      Controlled α B S (fun p ↦ fderiv ℝ (fderiv ℝ g) p.space) ∧
      Controlled α B S (fun p ↦ matrixLap (A p) (fderiv ℝ (fderiv ℝ g) p.space)) := by
  obtain ⟨b,hb⟩ := principal_control K hc D ha
  have h₁ (z : EU) (hz : z ∈ Metric.closedBall o r) :
      ContDiffAt ℝ 2 (fderiv ℝ g) z := (hg z hz).fderiv_right (by norm_num)
  have h₂ (z : EU) (hz : z ∈ Metric.closedBall o r) :
      ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ g)) z := (h₁ z hz).fderiv_right (by norm_num)
  obtain ⟨L,hL⟩ := spatial_control ha o r (g := fun y ↦ (g y, fderiv ℝ g y))
    (fun z hz ↦ (((hg z hz).of_le (by norm_num)).prodMk
      ((h₁ z hz).of_le (by norm_num))).contDiffWithinAt)
  obtain ⟨J,hJ⟩ := spatial_control ha o r (g := fderiv ℝ (fderiv ℝ g))
    (fun z hz ↦ (h₂ z hz).contDiffWithinAt)
  let e := EuclideanSpace.basisFun ι ℝ
  let Z := fun i j y ↦ fderiv ℝ (fderiv ℝ g) y (e i) (e j)
  have hZ (i j : ι) : ContDiffOn ℝ 1 (Z i j) (Metric.closedBall o r) :=
    fun z hz ↦ (((h₂ z hz).clm_apply contDiffAt_const).clm_apply contDiffAt_const).contDiffWithinAt
  choose W hW using fun i j ↦ spatial_control ha o r (hZ i j)
  let m := ContinuousLinearMap.lsmul ℝ ℝ (E := F)
  let H := fun i j ↦ 2 * (2 * ‖m‖₊ * b) * W i j
  refine ⟨max (max L J) (∑ i, ∑ j, H i j),?_⟩
  intro S hs A hA hD
  refine ⟨(hL S hs).mono (Subset.refl _) ((le_max_left _ _).trans (le_max_left _ _)),
    (hJ S hs).mono (Subset.refl _) ((le_max_right _ _).trans (le_max_left _ _)),?_⟩
  have hentry (i j : ι) : Controlled α (H i j) S (fun p ↦ A p i j • Z i j p.space) := by
    have hm : Controlled α ‖m‖₊ S (fun _ ↦ m) := ⟨fun _ _ ↦ le_rfl,HolderWith.const⟩
    exact (hm.apply (hb S A hA hD i j)).apply (hW i j S hs)
  exact (quant_sum Finset.univ (fun i ↦ quant_sum Finset.univ
    (hentry i))).mono (Subset.refl _) (le_max_right _ _)

private theorem lower_sub {u : ℝ → EU → F} {g : EU → F} {p : ParabolicPoint EU}
    (hu : ContDiffAt ℝ 2 (u p.time) p.space) (hg : ContDiffAt ℝ 3 g p.space) :
    lower (fun t y ↦ u t y - g y) p =
      lower u p - lower (fun _ ↦ g) p := by
  unfold lower
  rw [fderiv_fun_sub (hu.differentiableAt (by norm_num))
    (hg.differentiableAt (by norm_num))]
  rfl

private theorem hessian_sub {u g : EU → F} {x : EU}
    (hu : ContDiffAt ℝ 2 u x) (hg : ContDiffAt ℝ 3 g x) :
    fderiv ℝ (fderiv ℝ (fun y ↦ u y - g y)) x =
      fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ g) x := by
  ext v w
  have h := congrArg (fun B ↦ B ![v,w])
    (iteratedFDeriv_sub_apply (i := 2) hu (hg.of_le (by norm_num)))
  simpa only [iteratedFDeriv_two_apply, _root_.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using! h

private theorem equation_sub {t : ℝ} {u : ℝ → EU → F} {g : EU → F} {x : EU} {A : M} {f : F}
    (hu : ContDiffAt ℝ 2 (u t) x) (hg : ContDiffAt ℝ 3 g x)
    (ht : HasDerivWithinAt (fun s ↦ u s x)
      (matrixLap A (fderiv ℝ (fderiv ℝ (u t)) x) + f) (Icc 0 T) t) :
    HasDerivWithinAt (fun s ↦ u s x - g x)
      (matrixLap A (fderiv ℝ (fderiv ℝ (fun y ↦ u t y - g y)) x) +
        (f + matrixLap A (fderiv ℝ (fderiv ℝ g) x))) (Icc 0 T) t := by
  have h (B D : EU →L[ℝ] EU →L[ℝ] F) : matrixLap A (B - D) =
      matrixLap A B - matrixLap A D := by
    simp only [matrixLap, _root_.sub_apply, smul_sub, Finset.sum_sub_distrib]
  rw [hessian_sub hu hg, h, add_comm f, ← add_assoc, sub_add_cancel]
  exact ht.sub_const _

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem ctrl_sub {Q : Set (ParabolicPoint E)} {f g : ParabolicPoint E → F} {B : ℝ≥0}
    (hf : Controlled α C Q f) (hg : Controlled α B Q g) :
    Controlled α (C+B) Q (fun p ↦ f p - g p) := by
  have h : Controlled α B Q (fun p ↦ -g p) := by
    refine ⟨fun p hp ↦ by rw [norm_neg]; exact hg.1 p hp,?_⟩
    intro p q
    simpa only [Set.domRestrict_apply, edist_neg_neg] using hg.2 p q
  simpa only [sub_eq_add_neg] using add_control hf h

variable [DecidableEq ι] [Nonempty ι]

/-- Uniform interior estimate with prescribed smooth initial trace. The
same radius and constant work for every admissible variable principal
matrix and every solution. The additive constant accounts for the trace,
including its second derivative contracted against the actual matrix. -/
theorem exists_initial_radius (K : Set M) (hc : IsCompact K) (hK : ∀ A ∈ K, A.PosDef)
    (D : ℝ≥0) (ha : 0 < α) (hl : α < 1) (hR₀ : 0 < R₀)
    (o : EU) (r : ℝ) (g : EU → F) (hg : ∀ x ∈ Metric.closedBall o r, ContDiffAt ℝ 3 g x) :
    ∃ R : ℝ≥0, 0 < R ∧ R < R₀ ∧ ∃ H : ℝ≥0, ∀ (x : EU) (T : ℝ≥0),
      Metric.closedBall x (R : ℝ) ⊆ Metric.closedBall o r → 0 < T → T ≤ R^2 →
      ∀ A : ℝ → EU → M,
      (∀ p ∈ cylinder x R T, A p.time p.space ∈ K) →
      (∀ i j, LipschitzOnWith D (fun p : ParabolicPoint EU ↦ A p.time p.space i j)
        (cylinder x R T)) →
      ∀ C : ℝ≥0, ∀ u f : ℝ → EU → F, (∀ y ∈ Metric.closedBall x (R : ℝ), u 0 y = g y) →
      Controlled α C (cylinder x R T) (lower u) →
      Controlled α C (cylinder x R T) (fun p ↦ f p.time p.space) →
      (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (u p.time) p.space ∧
        HasDerivWithinAt (fun t ↦ u t p.space)
          (matrixLap (A p.time p.space) (fderiv ℝ (fderiv ℝ (u p.time)) p.space) +
            f p.time p.space) (Icc 0 T) p.time) →
      Controlled α (H * (1 + C)) (cylinder x (R / 2) T)
        (fun p ↦ fderiv ℝ (fderiv ℝ (u p.time)) p.space) := by
  obtain ⟨B,hB⟩ := initial_control K hc D hl.le o r g hg
  obtain ⟨R,hR,hRR,H,hH⟩ := exists_compact_hessian_radius K hc hK ha hl D hR₀
  refine ⟨R,hR,hRR,H * (1+B) + B,?_⟩
  intro x T hx ht ht' A hA hD C u f h₀ hu hf hd
  let v := fun t y ↦ u t y - g y
  let q := fun t y ↦ f t y + matrixLap (A t y) (fderiv ℝ (fderiv ℝ g) y)
  obtain ⟨hL,hJ,hP⟩ := hB (cylinder x R T) (fun _ h ↦ hx h.2)
    (fun p ↦ A p.time p.space) (fun {_} h ↦ hA _ h) hD
  have hv : Controlled α (C+B) (cylinder x R T) (lower v) :=
    transfer_control (ctrl_sub hu hL) (fun _ hp ↦ lower_sub (hd _ hp).1 (hg _ (hx hp.2)))
  have hq : Controlled α (C+B) (cylinder x R T) (fun p ↦ q p.time p.space) :=
    add_control hf hP
  have hcenter : A 0 x ∈ K := hA (parabolicPoint 0 x)
    ⟨⟨le_rfl,T.coe_nonneg⟩,Metric.mem_closedBall_self R.coe_nonneg⟩
  have h := hH x T ht ht' A hcenter (fun p hp ↦ hK _ (hA p hp)) hD (C+B) v q
    (fun y hy ↦ sub_eq_zero.mpr (h₀ y hy)) hv hq (fun p hp ↦
      ⟨(hd p hp).1.sub ((hg _ (hx hp.2)).of_le (by norm_num)),
      equation_sub (hd p hp).1 (hg _ (hx hp.2)) (hd p hp).2⟩)
  have hsub : cylinder x (R / 2) T ⊆ cylinder x R T :=
    cylinder_mono (half_le_self (bot_le : (0 : ℝ≥0) ≤ R)) le_rfl
  have hcost : H * (C+B) + B ≤ (H * (1+B) + B) * (1+C) := by
    calc
      _ ≤ H * (C+B) + B + (H + H * B * C + B * C) := le_add_right le_rfl
      _ = _ := by ring
  apply transfer_control ((add_control h (hJ.mono hsub le_rfl)).mono (Subset.refl _) hcost)
  intro p hp
  have hp' := hsub hp
  exact (sub_add_cancel _ _).symm.trans
    (congrArg (· + _) (hessian_sub (hd p hp').1 (hg _ (hx hp'.2))).symm)

/-- The true spatial Hessian of a space-time field in a Euclidean chart. -/
@[expose] def spatialSecond (u : ℝ → E → F) (p : ParabolicPoint E) : E →L[ℝ] E →L[ℝ] F :=
  fderiv ℝ (fderiv ℝ (u p.time)) p.space

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
  {b : ↥(closedForms n X)}

/-- Unweighted real Hessian estimate up to time zero. The trace is the
actual initial metric. Comparison and its local consequences supply all
principal-coefficient hypotheses, leaving only the lower jets and the
quadratic source of the flow to control on the larger cylinder. -/
theorem initial_hessian_of_comparison (hb : IsKahler b) {U : Set X} (hu : IsOpen U)
    (e : Chart n X) (L : EU ≃L[ℝ] V) (o : EU) {r R' : ℝ} (hr : r < R')
    (hs : MapsTo L (Metric.closedBall o R') e.val.target)
    (hin : ∀ y ∈ Metric.closedBall o R', e.val.symm (L y) ∈ U)
    {N : ℝ} (hN : 0 < N) (ha : 0 < α) (hl : α < 1) (hR₀ : 0 < R₀) :
    ∀ a : ↥(closedForms n X), IsKahler a →
      ∃ R : ℝ≥0, 0 < R ∧ R < R₀ ∧ ∃ H : ℝ≥0,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn a w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ (x : EU) (T : ℝ≥0), Metric.closedBall x (R : ℝ) ⊆ Metric.closedBall o r →
      0 < T → T ≤ R^2 → ENNReal.ofReal T < τ →
      let g := fun t ↦ metricMatrix (w t) e
      let G := fun t ↦ g t ∘ L
      let Q := fun t y ↦ metricHeatSource (G t y) (fderiv ℝ (g t) (L y))
      ∀ C : ℝ≥0, Controlled α C (cylinder x R T) (lower G) →
        Controlled α C (cylinder x R T) (fun p ↦ Q p.time p.space) →
        Controlled α (H * (1+C)) (cylinder x (R / 2) T) (spatialSecond G) := by
  obtain ⟨K,hc,hK,_,hD⟩ := principal_parabolic_of_comparison hb hu e L o hr hs hin hN
  intro a ha'
  obtain ⟨D,hD'⟩ := hD a ha'
  have hm := hs.mono_left (Metric.closedBall_subset_closedBall hr.le)
  have hg (y : EU) (hy : y ∈ Metric.closedBall o r) :
      ContDiffAt ℝ 3 (metricMatrix a e ∘ L) y := by
    have h : ContDiffAt ℝ 3 (metricMatrix a e) (L y) :=
      (metricMatrix_smooth _ e (hm hy)).of_le (by simp)
    exact h.comp y L.contDiff.contDiffAt
  obtain ⟨R,hR,hRR,H,hH⟩ :=
    exists_initial_radius K hc hK D ha hl hR₀ o r (metricMatrix a e ∘ L) hg
  refine ⟨R,hR,hRR,H,?_⟩
  intro τ w hw hcomp x T hx ht ht' hτ g G Q C hu hf
  obtain ⟨hA,hD₀,_⟩ := hD' τ w hw hcomp
  let A := fun t y ↦ complexHeatMatrix L (G t y)
  have hsub : cylinder x R T ⊆ parabolicCylinder {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ}
      (Metric.closedBall o r) :=
    fun _ h ↦ ⟨⟨h.1.1,(ENNReal.ofReal_mono h.1.2).trans_lt hτ⟩,hx h.2⟩
  have hentry (i j : ι) : LipschitzOnWith D
      (fun p : ParabolicPoint EU ↦ A p.time p.space i j) (cylinder x R T) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun p hp q hq ↦ ?_
    have h := hD₀.2.dist_le_mul p (hsub hp) q (hsub hq)
    rw [dist_eq_norm] at h ⊢
    exact (Matrix.norm_apply_le_norm (A p.time p.space - A q.time q.space)).trans h
  obtain ⟨S,hS,hS'⟩ := KAWA.IsKahlerRicciFlowOn.finite_interval T.coe_nonneg hτ
  have hw' := hw S (T.coe_nonneg.trans_lt hS.2) hS'
  have h₀ (y : EU) (_ : y ∈ Metric.closedBall x (R : ℝ)) :
      G 0 y = (metricMatrix a e ∘ L) y := by
    change metricMatrix (w 0) e (L y) = _
    rw [hw'.2.1]
    rfl
  refine hH x T hx ht ht' A (fun _ h ↦ hA (hsub h)) hentry C G Q h₀ hu hf ?_
  intro p hp
  have hy := hm (hx hp.2)
  have hst : Icc (0 : ℝ) (T : ℝ) ⊆ Ico 0 S := fun _ h ↦ ⟨h.1,h.2.trans_lt hS.2⟩
  have h : ContDiffAt ℝ 2 (g p.time) (L p.space) := (metricMatrix_smooth _ e hy).of_le (by simp)
  exact ⟨h.comp p.space L.contDiff.contDiffAt,
    (hw'.hasDerivWithinAt_metricMatrix_heat (hst hp.1) e L hy).mono hst⟩

end KAWA.OpenDomain
