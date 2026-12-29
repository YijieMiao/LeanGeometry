module

public import LeanGeometry.KahlerRicciFlow.ScalarLogFlow
import LeanGeometry.Analysis.PDE.TimeBootstrap
import all LeanGeometry.Geometry.Kahler.SmoothMetricFamily
import all LeanGeometry.KahlerRicciFlow.ScalarEvolution
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Joint smoothness across an interior time slice

KAWA §3.4, pp. 17–18. Once the joined scalar solution has continuous
spatial derivatives and satisfies the first time derivative equation,
bootstrap on slabs containing the join in their interior. Use the given
initial local extensions only at time zero.
-/

public section

namespace KAWA

open Set Filter
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000

variable {n : ℕ}

local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Hess" => V →L[ℝ] V →L[ℝ] ℝ

private theorem smooth_volume_rhs {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {p : L} {A : L → Mat} {d : L → ℝ} {H : L → Hess}
    (hA : ContDiffAt ℝ ∞ A p) (hd : ContDiffAt ℝ ∞ d p) (hH : ContDiffAt ℝ ∞ H p)
    (hp : 0 < (A p + leviMatrix (H p)).det.re) (hv : 0 < d p) :
    ContDiffAt ℝ ∞ (fun q ↦ Real.log
      ((n.factorial : ℝ) * (A q + leviMatrix (H q)).det.re / d q)) p := by
  have hL : ContDiff ℝ ∞ (leviCLM n) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Hess) (F := Mat) (leviCLM n)
  have hl : ContDiffAt ℝ ∞ (fun q ↦ leviMatrix (H q)) p :=
    hL.contDiffAt.comp p hH
  exact (((contDiffAt_const (c := (n.factorial : ℝ))).mul
    (smooth_det_re (hA.add hl))).div hd hv.ne').log
      (div_pos (mul_pos (factorial_pos_real n) hp) hv).ne'

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b χ : ↥(closedForms n X)} {T S : ℝ}

local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

set_option maxHeartbeats 1500000 in
private theorem smooth_evolution_slab {φ : ℝ → FunR} (e : Chart n X) (Ω : PositiveVolume n X)
    {R : ℝ} (hR : 0 < R) (hRS : R < S)
    (hc : ∀ (e : Chart n X) (j : ℕ), ContinuousOn (fun p : ℝ × V ↦
      iteratedFDeriv ℝ j (φ p.1 ∘ e.val.symm) p.2) (Ico 0 S ×ˢ e.val.target))
    (he : ∀ t ∈ Ico 0 S, IsKahler (b + t • χ + ddC n X (φ t)) ∧
      ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
        (kahlerLog (b + t • χ + ddC n X (φ t)) Ω x) (Ico 0 S) t) :
    ContDiffOn ℝ ∞ (fun p : V × ℝ ↦ φ p.2 (e.val.symm p.1))
      (e.val.target ×ˢ Icc 0 R) := by
  have sub : Icc (0 : ℝ) R ⊆ Ico 0 S := fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hRS⟩
  refine LeanGeometry.contDiffOn_of_spatial_jets_evolution e.val.open_target hR
    (fun q ↦ Real.log ((n.factorial : ℝ) * (metricMatrix b e q.1.1 +
      q.1.2 • metricMatrix χ e q.1.1 + leviMatrix q.2.2.2).det.re / Ω.density e q.1.1))
    (fun p hp ↦ smooth_in_chart (φ p.2) e hp.1) ?_ ?_ ?_
  · exact fun j ↦ (hc e j).comp (continuousOn_snd.prodMk continuousOn_fst)
      (fun _ hp ↦ ⟨sub hp.2, hp.1⟩)
  · intro p hp
    have hk := metricMatrix_det_pos (he p.2 (sub hp.2)).1 e hp.1
    rw [metricMatrix_add, metricMatrix_add, metricMatrix_smul, metricMatrix_ddC _ e hp.1] at hk
    have hA : ContDiffAt ℝ ∞ (fun q : V × ℝ ↦
        metricMatrix b e q.1 + q.2 • metricMatrix χ e q.1) p :=
      ((metricMatrix_smooth b e hp.1).comp p contDiffAt_fst).add
        (contDiffAt_snd.smul ((metricMatrix_smooth χ e hp.1).comp p contDiffAt_fst))
    have hd : ContDiffAt ℝ ∞ (fun q : V × ℝ ↦ Ω.density e q.1) p :=
      (Ω.smooth e _ hp.1).comp p contDiffAt_fst
    exact smooth_volume_rhs
      (A := (fun q : V × ℝ ↦ metricMatrix b e q.1 + q.2 • metricMatrix χ e q.1) ∘ Prod.fst)
      (d := (fun q : V × ℝ ↦ Ω.density e q.1) ∘ Prod.fst)
      (hA.comp _ contDiffAt_fst) (hd.comp _ contDiffAt_fst)
      contDiffAt_snd.snd.snd hk (Ω.positive e _ hp.1)
  · intro p hp
    obtain ⟨hk,hd⟩ := he p.2 (sub hp.2)
    have hd' := (hd (e.val.symm p.1)).mono sub
    rw [kahlerLog_chart hk Ω e hp.1, metricMatrix_add, metricMatrix_add,
      metricMatrix_smul, metricMatrix_ddC _ e hp.1] at hd'
    exact hd'

/-- Upgrade the first-order scalar evolution and joint continuity of all
spatial derivatives to local space-time smooth extensions on the lifespan.
No smoothness hypothesis at any positive join time is needed. -/
theorem smooth_of_spatial_evolution {φ : ℝ → FunR} (hT : 0 < T) (Ω : PositiveVolume n X)
    (hi : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T)
    (hc : ∀ (e : Chart n X) (j : ℕ), ContinuousOn (fun p : ℝ × V ↦
      iteratedFDeriv ℝ j (φ p.1 ∘ e.val.symm) p.2) (Ico 0 S ×ˢ e.val.target))
    (he : ∀ t ∈ Ico 0 S, IsKahler (b + t • χ + ddC n X (φ t)) ∧
      ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
        (kahlerLog (b + t • χ + ddC n X (φ t)) Ω x) (Ico 0 S) t) :
    SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) S := by
  intro e t z ht hz
  rcases ht.1.eq_or_lt with h | h
  · subst t
    obtain ⟨G,hG,hg⟩ := hi e 0 z ⟨le_rfl,hT⟩ hz
    refine ⟨G,hG,?_⟩
    have hg' := eventually_nhdsWithin_iff.mp hg
    have hnear : ∀ᶠ p : ℝ × V in 𝓝 ((0 : ℝ), z), p.1 < T :=
      continuous_fst.continuousAt.eventually (gt_mem_nhds hT)
    filter_upwards [self_mem_nhdsWithin, hg'.filter_mono nhdsWithin_le_nhds,
      hnear.filter_mono nhdsWithin_le_nhds] with p hp hf ht'
    exact hf ⟨⟨hp.1.1, ht'⟩, hp.2⟩
  obtain ⟨R,htR,hRS⟩ := exists_between ht.2
  have hu := smooth_evolution_slab e Ω (h.trans htR) hRS hc he
  have hd := hu.contDiffAt (prod_mem_nhds (e.val.open_target.mem_nhds hz)
    (Icc_mem_nhds h htR))
  exact ⟨_, hd.comp (t,z) (contDiffAt_snd.prodMk contDiffAt_fst), EventuallyEq.rfl⟩

end KAWA
