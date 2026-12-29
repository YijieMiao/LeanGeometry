module

public import CutoffError
public import LeanGeometry.KahlerRicciFlow.HeatChart
import all CutoffError
import all ComplexSymbol
import all LeanGeometry.KahlerRicciFlow.ScalarEvolution

/-!
# Spatial jets of a localized solution of the chart heat equation

The terms involving the cutoff are estimated using the lower jets of the
solution. The remaining term is measured by the second spatial jet in the
parabolic gauge. All bounds hold uniformly on shorter time intervals.
-/

public section
namespace KAWA.Cutoff
open Set Filter ContinuousLinearMap
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal ENNReal Matrix.Norms.Elementwise Topology Manifold ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 280000

variable {E F G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {α B C D t r : ℝ≥0}

private theorem map_control {A : Set (ParabolicPoint E)}
    {v : ParabolicPoint E → F} (L : F →L[ℝ] G) (h : Controlled α C A v) :
    Controlled α (‖L‖₊ * C) A (fun p ↦ L (v p)) := by
  constructor
  · intro p hp
    exact (L.le_opNorm (v p)).trans (mul_le_mul_of_nonneg_left (h.1 p hp) (norm_nonneg _))
  · have h' := L.lipschitzWith.holderWith.comp h.2
    rw [one_mul, NNReal.coe_one, NNReal.rpow_one] at h'
    exact h'

omit [NormedSpace ℝ F] in
private theorem add_control {A : Set (ParabolicPoint E)}
    {v w : ParabolicPoint E → F} (hv : Controlled α C A v) (hw : Controlled α D A w) :
    Controlled α (C + D) A (fun p ↦ v p + w p) :=
  ⟨fun p hp ↦ (norm_add_le _ _).trans (add_le_add (hv.1 p hp) (hw.1 p hp)), hv.2.add hw.2⟩

omit [NormedSpace ℝ F] in
private theorem transfer_control {A : Set (ParabolicPoint E)} {v w : ParabolicPoint E → F}
    (hv : Controlled α C A v) (he : EqOn w v A) : Controlled α C A w := by
  have h : A.domRestrict w = A.domRestrict v := funext fun p ↦ he p.property
  exact ⟨fun p hp ↦ (he hp).symm ▸ hv.1 p hp, h.symm ▸ hv.2⟩

variable {ι : Type*} [Fintype ι]
local notation "EU" => EuclideanSpace ℝ ι
local notation "Cov" => (EU →L[ℝ] ℝ)
local notation "Hess" => (EU →L[ℝ] Cov)
variable {x : EuclideanSpace ℝ ι} {u : ℝ → EuclideanSpace ℝ ι → ℝ}

private theorem hessian_control (h : eParabolicC2HolderGaugeOn α (cylinder x r t) u ≤ C) :
    Controlled α C (cylinder x r t)
      (fun p ↦ fderiv ℝ (fderiv ℝ (u p.time)) p.space) := by
  simp only [← hessianCurryEquiv_iteratedFDeriv_two_eq_fderiv]
  constructor
  · intro p hp
    rw [LinearIsometryEquiv.norm_map]
    exact parabolicSpatialJet_norm_le h le_rfl hp
  · intro p q
    change edist (hessianCurryEquiv EU ℝ (parabolicSpatialJet 2 u p.val))
      (hessianCurryEquiv EU ℝ (parabolicSpatialJet 2 u q.val)) ≤ _
    rw [(hessianCurryEquiv EU ℝ).isometry.edist_eq]
    exact parabolicSpatialJet_holderWith_restrict h p q

private theorem linear_bound (L : F →L[ℝ] G) :
    ∃ B : ℝ≥0, ∀ {A : Set (ParabolicPoint E)} {C : ℝ≥0} {v : ParabolicPoint E → F},
      Controlled α C A v → Controlled α (B * C) A (fun p ↦ L (v p)) :=
  ⟨‖L‖₊, fun h ↦ map_control L h⟩

/-- A spatial cutoff preserves the joint Hölder bound on the real Hessian,
with an operator bound independent of the shorter time and the solution. -/
theorem exists_cutoff_hessian_bound (x : EU) (r : ℝ≥0) {χ : EU → ℝ}
    (hχ : ContDiff ℝ 3 χ) (ha : α ≤ 1) :
    ∃ B : ℝ≥0, ∀ t ≤ (1 : ℝ≥0), ∀ C D : ℝ≥0, ∀ u : ℝ → EU → ℝ,
      IsParabolicC2On (cylinder x r t) u →
      eParabolicC2HolderGaugeOn α (cylinder x r t) u ≤ C →
      Controlled α D (cylinder x r t) (lower u) →
      Controlled α (B * (C + D)) (cylinder x r t)
        (fun p ↦ fderiv ℝ (fderiv ℝ (χ * u p.time)) p.space) := by
  let mul := lsmul ℝ ℝ (E := Hess)
  let rank := smulRightL ℝ EU Cov
  let a := fun y ↦ mul (χ y)
  let b := fun y ↦ mul.flip (fderiv ℝ (fderiv ℝ χ) y)
  let c := fun y ↦ rank (fderiv ℝ χ y)
  have h₁ := hχ.fderiv_right (m := 2) (by norm_num)
  have h₂ := h₁.fderiv_right (m := 1) (by norm_num)
  have sa : ContDiff ℝ 1 a := mul.contDiff.comp (hχ.of_le (by norm_num))
  have sb : ContDiff ℝ 1 b := mul.flip.contDiff.comp h₂
  have sc : ContDiff ℝ 1 c := rank.contDiff.comp (h₁.of_le (by norm_num))
  obtain ⟨A, ha'⟩ := of_spatial (x := x) (R := r) (T := 1) ha sa
  obtain ⟨B, hb⟩ := of_spatial (x := x) (R := r) (T := 1) ha sb
  obtain ⟨K, hk⟩ := of_spatial (x := x) (R := r) (T := 1) ha sc
  let ev := ContinuousLinearMap.fst ℝ ℝ Cov
  let grad := ContinuousLinearMap.snd ℝ ℝ Cov
  let flip : Hess →L[ℝ] Hess := (ContinuousLinearMap.flipₗᵢ ℝ EU EU ℝ).toContinuousLinearEquiv
  refine ⟨2 * A + 2 * B * ‖ev‖₊ + 2 * K * ‖grad‖₊ + ‖flip‖₊ * (2 * K * ‖grad‖₊), ?_⟩
  intro t ht C D u hu hg hd
  have sub := cylinder_mono (x := x) (le_refl r) ht
  have h0 := (ha'.mono sub le_rfl).apply (hessian_control hg)
  have h1 := (hb.mono sub le_rfl).apply (map_control ev hd)
  have h2 := (hk.mono sub le_rfl).apply (map_control grad hd)
  have h3 := map_control flip h2
  refine transfer_control ((add_control (add_control (add_control h0 h1) h2) h3).mono
    (Subset.refl _) ?_) ?_
  · simp only [add_mul, mul_assoc]
    gcongr <;> first | exact le_add_right le_rfl | exact le_add_left le_rfl
  · intro p hp
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [product_hessian (hχ.of_le (m := 2) (by norm_num)).contDiffAt (hu.1 p hp)]
    rfl

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "RealH" => (V →L[ℝ] V →L[ℝ] ℝ)


private noncomputable def pullJet (L : EU ≃L[ℝ] V) : Hess →L[ℝ] RealH :=
  let S := L.symm.toContinuousLinearMap
  LinearMap.toContinuousLinearMap {
    toFun := fun H ↦ ((ContinuousLinearMap.compL ℝ V EU ℝ).flip S).comp (H.comp S)
    map_add' := by intro H K; ext v w; rfl
    map_smul' := by intro a H; ext v w; rfl }

private theorem pullJet_hessian (L : EU ≃L[ℝ] V) (v : EU → ℝ) (y : EU) :
    pullJet L (fderiv ℝ (fderiv ℝ v) y) =
      fderiv ℝ (fderiv ℝ (v ∘ L.symm)) (L y) := by
  ext a b
  have h := hessian_real_comp L v y (L.symm a) (L.symm b)
  rw [L.apply_symm_apply, L.apply_symm_apply] at h
  exact h.symm

/-- The complex Hessian of a cut-off solution in the original complex
coordinates is jointly Hölder in the parabolic distance. -/
theorem exists_cutoff_levi_bound (L : EU ≃L[ℝ] V) (x : EU) (r : ℝ≥0) {χ : EU → ℝ}
    (hχ : ContDiff ℝ 3 χ) (ha : α ≤ 1) :
    ∃ B : ℝ≥0, ∀ t ≤ (1 : ℝ≥0), ∀ C D : ℝ≥0, ∀ u : ℝ → EU → ℝ,
      IsParabolicC2On (cylinder x r t) u →
      eParabolicC2HolderGaugeOn α (cylinder x r t) u ≤ C →
      Controlled α D (cylinder x r t) (lower u) →
      Controlled α (B * (C + D)) (cylinder x r t)
        (fun p ↦ leviMatrix (fderiv ℝ (fderiv ℝ ((χ * u p.time) ∘ L.symm)) (L p.space))) := by
  obtain ⟨A, hA⟩ := exists_cutoff_hessian_bound x r hχ ha
  let H : Hess →L[ℝ] M := (leviCLM n).comp (pullJet L)
  obtain ⟨B, hB⟩ := linear_bound (α := α) (E := EU) (F := Hess) (G := M) H
  refine ⟨B * A, ?_⟩
  intro t ht C D u hu hg hd
  rw [mul_assoc]
  apply transfer_control (hB (hA t ht C D u hu hg hd))
  intro p _
  exact congrArg leviMatrix (pullJet_hessian L (χ * u p.time) p.space).symm

private theorem compact_control {S : Set V} (hk : IsCompact S) (ha : α ≤ 1)
    {d : V → F} (hd : ∀ z ∈ S, ContDiffAt ℝ 1 d z) :
    ∃ B : ℝ≥0, ∀ t : ℝ≥0, Controlled α B (parabolicCylinder (Icc 0 (t : ℝ)) S)
      (fun p ↦ d p.space) := by
  have hloc : LocallyLipschitzOn S d := by
    intro z hz
    obtain ⟨K, U, hU, hK⟩ := (hd z hz).exists_lipschitzOnWith
    exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hK⟩
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact hk
  obtain ⟨D, hD⟩ := hk.exists_bound_of_continuousOn hK.continuousOn
  let B : ℝ≥0 := ⟨max D 0, le_max_right _ _⟩
  have hb : B ≤ max (2 * B) K :=
    le_max_of_le_left (by rw [two_mul]; exact le_add_right le_rfl)
  refine ⟨max (2 * B) K, ?_⟩
  intro t
  let A := parabolicCylinder (Icc 0 (t : ℝ)) S
  have hnorm (p : ParabolicPoint V) (hp : p ∈ A) : ‖d p.space‖ ≤ B :=
    (hD _ hp.2).trans (le_max_left _ _)
  let w := A.domRestrict fun p ↦ d p.space
  have hz : HolderWith (2 * B) 0 w := holderWith_zero_of_norm_le (fun p ↦ hnorm p p.2)
  have hl : LipschitzWith K w := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    apply (hK.dist_le_mul p.val.space p.2.2 q.val.space q.2.2).trans
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) K.coe_nonneg
  exact ⟨fun p hp ↦ (hnorm p hp).trans (NNReal.coe_le_coe.mpr hb),
    hz.of_le_of_le hl.holderWith (by positivity) ha⟩

omit [NormedSpace ℝ F] in
private theorem pull_control {S : Set V} {φ : V → EU}
    (hφ : LipschitzOnWith B φ S) (hm : MapsTo φ S (Metric.closedBall x (r : ℝ)))
    {v : ParabolicPoint EU → F} (hv : Controlled α C (cylinder x r t) v) :
    Controlled α (max 1 (max 1 B ^ (α : ℝ)) * C)
      (parabolicCylinder (Icc 0 (t : ℝ)) S)
      (fun p ↦ v (parabolicPoint p.time (φ p.space))) := by
  let A := parabolicCylinder (Icc 0 (t : ℝ)) S
  let f : ↥A → ↥(cylinder x r t) := fun p ↦
    ⟨parabolicPoint p.val.time (φ p.val.space), p.property.1, hm p.property.2⟩
  have hl : LipschitzWith (max 1 B) f := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    have he : dist p.val q.val = max (|p.val.time - q.val.time| ^ (1 / 2 : ℝ))
        (dist p.val.space q.val.space) := by
      simpa only [parabolicPoint_time_space] using
        dist_parabolicPoint p.val.time q.val.time p.val.space q.val.space
    simp only [f, Subtype.dist_eq, dist_parabolicPoint, he]
    apply max_le
    · exact (le_max_left _ _).trans (le_mul_of_one_le_left (by positivity) (by simp))
    · exact (hφ.dist_le_mul _ p.property.2 _ q.property.2).trans
        (mul_le_mul (NNReal.coe_le_coe.mpr (le_max_right _ _)) (le_max_right _ _)
          dist_nonneg (by positivity))
  have hd := hv.2.comp hl.holderWith
  rw [mul_one, mul_comm] at hd
  constructor
  · intro p hp
    exact (hv.1 _ (f ⟨p, hp⟩).property).trans (NNReal.coe_le_coe.mpr
      (le_mul_of_one_le_left (by positivity) (le_max_left _ _)))
  · exact hd.mono (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private theorem bilinear_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : F →L[ℝ] G →L[ℝ] H) :
    ∃ B : ℝ≥0, ∀ {A : Set (ParabolicPoint E)} {C D : ℝ≥0}
      {v : ParabolicPoint E → F} {w : ParabolicPoint E → G},
      Controlled α C A v → Controlled α D A w →
      Controlled α (B * C * D) A (fun p ↦ L (v p) (w p)) := by
  refine ⟨2 * ‖L‖₊, ?_⟩
  intro A C D v w hv hw
  rw [mul_assoc 2]
  exact (map_control L hv).apply hw

private noncomputable def matrixProd (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A ↦ LinearMap.toContinuousLinearMap {
      toFun := fun Z ↦ A * Z
      map_add' := Matrix.mul_add A
      map_smul' := fun r Z ↦ Matrix.mul_smul A r Z }
    map_add' := by
      intro A B
      apply ContinuousLinearMap.ext
      exact Matrix.add_mul A B
    map_smul' := by
      intro r A
      apply ContinuousLinearMap.ext
      exact Matrix.smul_mul r A }

open Matrix

private theorem conjugation_bound :
    ∃ B : ℝ≥0, ∀ {A : Set (ParabolicPoint V)} {C D : ℝ≥0} {v w : ParabolicPoint V → M},
      Controlled α C A v → Controlled α D A w →
      Controlled α (B * C * C * D) A (fun p ↦ (v p)ᴴ * w p * v p) := by
  let adj : M →L[ℝ] M := (starL ℝ).toContinuousLinearMap
  obtain ⟨K, hk⟩ := linear_bound (E := V) (F := M) (G := M) (α := α) adj
  obtain ⟨L, hl⟩ := bilinear_bound (E := V) (F := M) (G := M) (H := M) (α := α) (matrixProd n)
  refine ⟨L * L * K, ?_⟩
  intro A C D v w hv hw
  rw [show L * L * K * C * C * D = L * (L * (K * C) * D) * C by ring]
  exact hl (hl (hk hv) hw) hv

private noncomputable def transitionMatrix (φ : V → V) (z : V) : M :=
  LinearMap.toMatrix' (fderiv ℂ φ z).toLinearMap

private theorem transition_smooth {φ : V → V} {z : V}
    (hφ : ContDiffAt ℂ ω φ z) : ContDiffAt ℝ 1 (transitionMatrix φ) z := by
  have hd := hφ.fderiv_right (m := ω) (by simp)
  have h : ContDiffAt ℂ ω (transitionMatrix φ) z := by
    change ContDiffAt ℂ ω (fun y ↦ (transitionMatrix φ y : Fin n → Fin n → ℂ)) z
    exact contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦
      contDiffAt_pi.mp (hd.clm_apply (contDiffAt_const (c := Pi.single j 1))) i
  exact (h.of_le (by simp)).restrict_scalars ℝ

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- Transport the localized complex Hessian from chart `a` to chart `e`
on any compact subset of their overlap mapping into the controlled ball.
The constant is uniform in time, the solution and its extension outside
the source chart. No regularity of the global extension is assumed. -/
theorem exists_cutoff_overlap_bound (L : EU ≃L[ℝ] V) (x : EU) (r : ℝ≥0)
    (a e : Chart n X) {S : Set V} (hk : IsCompact S) (he : S ⊆ e.val.target)
    (hs : ∀ z ∈ S, e.val.symm z ∈ a.val.source)
    (hm : ∀ z ∈ S, L.symm (a.val (e.val.symm z)) ∈ Metric.closedBall x (r : ℝ))
    {χ : EU → ℝ} (hχ : ContDiff ℝ 3 χ) (ha : α ≤ 1) :
    ∃ B : ℝ≥0, ∀ t ≤ (1 : ℝ≥0), ∀ C D : ℝ≥0, ∀ u : ℝ → EU → ℝ,
      IsParabolicC2On (cylinder x r t) u →
      eParabolicC2HolderGaugeOn α (cylinder x r t) u ≤ C →
      Controlled α D (cylinder x r t) (lower u) →
      ∀ v : ℝ → X → ℝ,
        (∀ τ ∈ Icc 0 (t : ℝ), ∀ y ∈ a.val.source,
          v τ y = χ (L.symm (a.val y)) * u τ (L.symm (a.val y))) →
        Controlled α (B * (C + D)) (parabolicCylinder (Icc 0 (t : ℝ)) S)
          (fun p ↦ chartLevi (v p.time) e p.space) := by
  let φ := a.val ∘ e.val.symm
  let ψ := L.symm ∘ φ
  have hφ (z) (hz : z ∈ S) : ContDiffAt ℂ ω φ z :=
    chart_change_contDiffAt e a (he hz) (hs z hz)
  have hψ : LocallyLipschitzOn S ψ := by
    intro z hz
    have h := ((hφ z hz).of_le (m := 1) (by simp)).restrict_scalars ℝ
    obtain ⟨K, W, hw, hK⟩ := (L.symm.contDiff.contDiffAt.comp z h).exists_lipschitzOnWith
    exact ⟨K, W, mem_nhdsWithin_of_mem_nhds hw, hK⟩
  obtain ⟨P, hp⟩ := hψ.exists_lipschitzOnWith_of_compact hk
  obtain ⟨R, hR⟩ := compact_control hk ha (fun z hz ↦ transition_smooth (hφ z hz))
  obtain ⟨K, hK⟩ := conjugation_bound (α := α) (n := n)
  obtain ⟨B, hB⟩ := exists_cutoff_levi_bound L x r hχ ha
  refine ⟨K * R * R * (max 1 (max 1 P ^ (α : ℝ)) * B), ?_⟩
  intro t ht C D u hu hg hd v hv
  have hl := pull_control hp (show MapsTo ψ S (Metric.closedBall x (r : ℝ)) from
    fun z hz ↦ hm z hz) (hB t ht C D u hu hg hd)
  have h := hK (hR t) hl
  rw [mul_assoc (K * R * R), mul_assoc (max 1 _)]
  refine transfer_control h ?_
  intro p hq
  let z := φ p.space
  have hz : z ∈ a.val.target := a.val.map_source (hs _ hq.2)
  have hval : v p.time ∘ a.val.symm =ᶠ[𝓝 z] (χ * u p.time) ∘ L.symm := by
    filter_upwards [a.val.open_target.mem_nhds hz] with y hy
    simp only [Function.comp_apply, hv _ hq.1 _ (a.val.map_target hy),
      a.val.right_inv hy, Pi.mul_apply]
  have hc : ContDiffAt ℝ 2 (v p.time ∘ a.val.symm) z := by
    have hsp : ContDiffAt ℝ 2 (u p.time) (L.symm z) :=
      hu.1 (parabolicPoint p.time (L.symm z)) ⟨hq.1, hm _ hq.2⟩
    have hd' := ((hχ.of_le (m := 2) (by norm_num)).contDiffAt.mul hsp).comp
      (f := L.symm) z L.symm.contDiff.contDiffAt
    exact hd'.congr_of_eventuallyEq hval
  have hlev : chartLevi (v p.time) a z =
      leviMatrix (fderiv ℝ (fderiv ℝ ((χ * u p.time) ∘ L.symm)) (L (L.symm z))) := by
    rw [L.apply_symm_apply]
    exact congrArg leviMatrix ((hval.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ))
  exact (chartLevi_change e a (he hq.2) (hs _ hq.2) hc).trans
    (congrArg (fun Z ↦ (transitionMatrix φ p.space)ᴴ * Z * transitionMatrix φ p.space) hlev)

end KAWA.Cutoff
