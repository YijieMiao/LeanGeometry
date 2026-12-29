module

public import MovingMatrix
public import ShiftIdentify
public import ShiftPatch
import Mathlib.Tactic.Linarith

/-!
# The local parameter equation for a global potential variation

Subtract the shifted log determinant and shifted source from their
unshifted counterparts before extending the difference. That difference
vanishes off the support of the translation. On the support the second
cutoff is identically one, so the patched equation gives exactly the
transformed equation, including the original value of the time derivative.
-/

public section
namespace KAWA.LocalShift
open Set Filter Matrix LeanGeometry KAWA.Cutoff
open scoped NNReal Topology ContDiff Matrix.Norms.Elementwise ComplexOrder Manifold
open DifferentialGeometry.Analysis.Schauder

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxSynthPendingDepth 3

variable {n : ℕ} {ι : Type} [Fintype ι] {α : ℝ≥0}
local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
local notation "D" => (potentialDomain s e K U (α : ℝ))
local notation "P" => ChartPoints s K
local notation "H" => (chartForcing s e K (α : ℝ))

private theorem residual_balance {d f r s b c x y : ℝ}
    (hf : f = d - b) (hr : r = b + x) (hs : s = c + y)
    (he : f + (r - s) = x) : d - c = y := by
  linarith only [hf,hr,hs,he]

variable (x : EuclideanSpace ℝ ι) (r : ℝ≥0)
local notation "Q" => cylinder x r 1
local notation "G" => (holderGraph (Prod.fst : Q × Q → Q) Prod.snd
  (fun q ↦ dist (Prod.fst q) (Prod.snd q) ^ (α : ℝ)))

private theorem patch_exact (L : EU ≃L[ℝ] V) (i : ↥s) {χ η : EU → ℝ}
    (hηs : tsupport η ⊆ Metric.ball x (r : ℝ)) (hη₁ : ∀ z ∈ tsupport χ, η z = 1)
    (T : ↥G →L[ℝ] ↥H)
    (hT : ∀ w : ↥G,
      (∀ z, ∀ hz : z ∈ Metric.closedBall x (r : ℝ), ∀ t : ↥J,
        (T w).val.1 ((e i).val.symm (L z),t) =
          η z * w.val.1 ⟨parabolicPoint t.val z,t.property,hz⟩) ∧
      ∀ y ∉ ((e i).val.symm ∘ L) '' tsupport η, ∀ t : ↥J, (T w).val.1 (y,t) = 0)
    (w : ↥G) (hw : ∀ p : ↥Q, p.val.space ∉ tsupport χ → w.val.1 p = 0) :
    (∀ z, ∀ hz : z ∈ Metric.closedBall x (r : ℝ), ∀ t : ↥J,
      (T w).val.1 ((e i).val.symm (L z),t) =
        w.val.1 ⟨parabolicPoint t.val z,t.property,hz⟩) ∧
    ∀ y ∉ ((e i).val.symm ∘ L) '' tsupport χ, ∀ t : ↥J, (T w).val.1 (y,t) = 0 := by
  have h (z) (hz : z ∈ Metric.closedBall x (r : ℝ)) (t : ↥J) :
      (T w).val.1 ((e i).val.symm (L z),t) =
        w.val.1 ⟨parabolicPoint t.val z,t.property,hz⟩ := by
    rw [(hT w).1 z hz t]
    by_cases he : z ∈ tsupport χ
    · rw [hη₁ z he,one_mul]
    · rw [hw ⟨parabolicPoint t.val z,t.property,hz⟩ he,mul_zero]
  refine ⟨h,?_⟩
  intro y hy t
  by_cases he : y ∈ ((e i).val.symm ∘ L) '' tsupport η
  · obtain ⟨z,hz,rfl⟩ := he
    have hz' := Metric.ball_subset_closedBall (hηs hz)
    exact (h z hz' t).trans (hw _ (fun hv ↦ hy ⟨z,hv,rfl⟩))
  exact (hT w).2 y he t

private theorem source_off (L : EU ≃L[ℝ] V) (c : Chart n X) (g : ℝ → ↥(closedForms n X))
    (Y : X × ↥J → ℝ) {χ : EU → ℝ} (a : EU) (v : ↥D) (t : ↥J)
    {z : EU} (hz : z ∉ tsupport χ) :
    let W := fun b : EU ↦
      let A := movingMatrix L c g χ b t.val z
      let B := A + movingLevi L c χ b v t.val z
      Real.log (B.det.re / A.det.re) + Y (c.val.symm (L (shift χ b z)),t)
    W 0 = W a := by
  dsimp only
  rw [movingLevi_off L c hz a v t.val, movingMatrix_zero, movingMatrix, shift_off hz a,
    shift_off hz 0]

private theorem source_zero (L : EU ≃L[ℝ] V) (c : Chart n X) (g : ℝ → ↥(closedForms n X))
    (Y : X × ↥J → ℝ) (χ : EU → ℝ) (v : ↥D) (t : ↥J) (z : EU) :
    let A := movingMatrix L c g χ 0 t.val z
    let B := A + movingLevi L c χ 0 v t.val z
    let A₀ := metricMatrix (g t.val) c (L z)
    let B₀ := A₀ + chartLevi (fun y ↦ potentialValue v (y,t.val)) c (L z)
    Real.log (B.det.re / A.det.re) + Y (c.val.symm (L (shift χ 0 z)),t) =
      Real.log (B₀.det.re / A₀.det.re) + Y (c.val.symm (L z),t) := by
  dsimp only
  rw [movingLevi_zero,movingMatrix_zero,shift,smul_zero,add_zero]

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]

/-- The patched equation is jointly smooth, agrees with the original
residual on the entire zero section, and identifies every nearby
solution by its center values on the full half-open time interval. -/
theorem exists_shift_equation (L : EU ≃L[ℝ] V)
    (ha : 0 < α) (hl : α ≤ 1) (ho : ∀ j, IsOpen (U j)) (hk : ∀ j, K j ⊆ U j)
    (hK : ∀ j, IsCompact (K j) ∧ K j ⊆ (e j).val.target)
    (hcov : ∀ y, ∃ j ∈ s, y ∈ (e j).val.source ∧ (e j).val y ∈ interior (K j))
    (i : ↥s) (hm : MapsTo L (Metric.closedBall x (r : ℝ)) (K i))
    {χ η : EU → ℝ} (hc : ContDiff ℝ ∞ χ) (hb : ∀ z, χ z ∈ J)
    (hs : tsupport χ ⊆ Metric.ball x (r : ℝ)) (hx : χ x = 1)
    (hη : ContDiff ℝ 1 η) (hηs : tsupport η ⊆ Metric.ball x (r : ℝ))
    (hη₁ : ∀ z ∈ tsupport χ, η z = 1)
    (g : ℝ → ↥(closedForms n X)) (hp : ∀ t ∈ J, IsKahler (g t))
    (Y : X × ↥J → ℝ) (u : ↥D) (F : ↥D → ↥H) (hF : ContDiffAt ℝ ∞ F u)
    (hFv : ∀ᶠ v in 𝓝 u, ∀ p : P,
      let A := metricMatrix (g p.2.val.1) (e p.1) p.2.val.2
      let B := A + chartLevi (fun y ↦ potentialValue v (y,p.2.val.1)) (e p.1) p.2.val.2
      B.PosDef ∧ (F v).val.1 (chartPoint e p) =
        v.val.2.1.val.1 (chartPoint e p) - Real.log (B.det.re / A.det.re))
    (hFu : ∀ p, (F u).val.1 p = Y p)
    (R : EU × ↥D → ↥G) (hR : ContDiffAt ℝ ∞ R (0,u))
    (hRv : ∀ᶠ y in 𝓝 ((0 : EU),u), ∀ p : ↥Q,
      let z := p.val.space
      let t := p.val.time
      let A := movingMatrix L (e i) g χ y.1 t z
      let B := A + movingLevi L (e i) χ y.1 y.2 t z
      B.PosDef ∧ (R y).val.1 p = Real.log (B.det.re / A.det.re) +
        Y ((e i).val.symm (L (shift χ y.1 z)),⟨t,p.property.1⟩)) :
    ∃ Φ : EU × ↥D → ↥H, ContDiffAt ℝ ∞ Φ (0,u) ∧
      (∀ v, Φ (0,v) = F v) ∧ ∀ᶠ y in 𝓝 ((0 : EU),u), Φ y = F u →
        ∀ t ∈ Ico (0 : ℝ) 1, potentialValue y.2 ((e i).val.symm (L x),t) =
          potentialValue u ((e i).val.symm (L (x + y.1)),t) := by
  refine (exists_patch_forcing x r L hK ha hl i hm hη hηs).elim fun T hT ↦ ?_
  let W := fun y : EU × ↥D ↦ R (0,y.2) - R y
  let Φ := fun y : EU × ↥D ↦ F y.2 + T (W y)
  have h₀ : ContDiffAt ℝ ∞ (fun y : EU × ↥D ↦ ((0 : EU),y.2)) (0,u) :=
    contDiffAt_const.prodMk contDiffAt_snd
  have hW : ContDiffAt ℝ ∞ W (0,u) := (hR.comp (0,u) h₀).sub hR
  refine ⟨Φ,(hF.comp (0,u) contDiffAt_snd).add (T.contDiff.contDiffAt.comp (0,u) hW),?_,?_⟩
  · intro v
    change F v + T (R (0,v) - R (0,v)) = F v
    rw [sub_self,map_zero,add_zero]
  let A := fun p : P ↦ metricMatrix (g p.2.val.1) (e p.1) p.2.val.2
  have hu (p : P) :
      let H₀ := chartLevi (fun y ↦ potentialValue u (y,p.2.val.1)) (e p.1) p.2.val.2
      (A p).PosDef ∧ (A p + H₀).PosDef ∧
      u.val.2.1.val.1 (chartPoint e p) - Real.log ((A p + H₀).det.re / (A p).det.re) =
        Y (chartPoint e p) := by
    have h := hFv.self_of_nhds p
    exact ⟨metricMatrix_posDef (hp _ p.2.property.1) _ ((hK p.1).2 p.2.property.2),
      h.1,h.2.symm.trans (hFu _)⟩
  have hcenter := eventually_center_eq L ho hk (fun j ↦ (hK j).2) hcov i x r hm
    hc hb hs hx u A Y hu
  have ha₀ : Tendsto (Prod.fst : EU × ↥D → EU) (𝓝 (0,u)) (𝓝 0) :=
    continuous_fst.tendsto _
  have hv₀ : Tendsto (Prod.snd : EU × ↥D → ↥D) (𝓝 (0,u)) (𝓝 u) :=
    continuous_snd.tendsto _
  filter_upwards [ha₀.eventually hcenter,hv₀.eventually hFv,hRv,
    h₀.continuousAt.eventually hRv] with y hident hv hr hr₀
  intro hΦ
  have hdiff (p : ↥Q) (hz : p.val.space ∉ tsupport χ) : (W y).val.1 p = 0 := by
    change (R (0,y.2)).val.1 p - (R y).val.1 p = 0
    apply sub_eq_zero.mpr
    exact (hr₀ p).2.trans ((source_off L (e i) g Y y.1 y.2
      ⟨p.val.time,p.property.1⟩ hz).trans (hr p).2.symm)
  have hpatch := patch_exact x r L i hηs hη₁ T hT (W y) hdiff
  have hsum (b : X × ↥J) :
      (F y.2).val.1 b + (T (W y)).val.1 b = Y b :=
    (congrArg (fun f : ↥H ↦ f.val.1 b) hΦ).trans (hFu b)
  apply hident y.2
  · intro z hz t hz' p w B
    let q : ↥Q := ⟨parabolicPoint t.val z,t.property,hz⟩
    let p₀ : P := ⟨i,⟨(t.val,L z),t.property,hm hz⟩⟩
    have hbase := (hr₀ q).2.trans (source_zero L (e i) g Y χ y.2 t z)
    have hsum₀ := hsum (chartPoint e p₀)
    have hc₀ : (F y.2).val.1 (chartPoint e p₀) +
        ((R (0,y.2)).val.1 q - (R y).val.1 q) = Y (chartPoint e p₀) :=
      (congrArg ((F y.2).val.1 (chartPoint e p₀) + ·)
        (hpatch.1 z hz t).symm).trans hsum₀
    exact ⟨(hr q).1,residual_balance (hv p₀).2 hbase (hr q).2 hc₀⟩
  · intro p houtside H₀
    let b := chartPoint e p
    have hzero : (T (W y)).val.1 b = 0 := hpatch.2 b.1 houtside b.2
    have he := (congrArg ((F y.2).val.1 b + ·) hzero).trans (add_zero _)
    exact ⟨(hv p).1,(hv p).2.symm.trans (he.symm.trans (hsum b))⟩

end KAWA.LocalShift
