module

public import SmoothRecovery
public import ChartHessian

/-!
# The transformed real jets of a graph variation

A localized shift entails a term containing all components of the real
Hessian. The interior estimate and the operator norm parameter theorem
give joint smoothness of these terms in the original Hölder norm.
-/

public section
namespace KAWA.LocalShift
open Set Filter LeanGeometry KAWA.Cutoff
open scoped ContDiff Topology NNReal
open DifferentialGeometry.Analysis.Schauder

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxSynthPendingDepth 3

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {α M : ℝ≥0}
local notation "J" => ((E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ)))

private theorem jets_linear {g : Z → E → ℝ} {z : E}
    (hs : ∀ v, ContDiffAt ℝ 2 (g v) z)
    (ha : ∀ u v, g (u+v) = g u + g v)
    (hm : ∀ (c : ℝ) v, g (c • v) = c • g v) :
    let D := fun v => (fderiv ℝ (g v) z, fderiv ℝ (fderiv ℝ (g v)) z)
    (∀ u v, D (u+v) = D u + D v) ∧ ∀ (c : ℝ) v, D (c • v) = c • D v := by
  intro D
  constructor
  · intro u v
    unfold D
    rw [ha, fderiv_add ((hs u).differentiableAt (by norm_num))
      ((hs v).differentiableAt (by norm_num))]
    refine Prod.ext rfl ?_
    ext x y
    have e := congrArg (fun F => F ![x,y])
      (iteratedFDeriv_add_apply (i := 2) (hs u) (hs v))
    simpa only [iteratedFDeriv_two_apply,_root_.add_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one] using! e
  · intro c v
    unfold D
    rw [hm, fderiv_const_smul ((hs v).differentiableAt (by norm_num))]
    refine Prod.ext rfl ?_
    ext x y
    have e := congrArg (fun F => F ![x,y])
      (iteratedFDeriv_const_smul_apply (i := 2) (a := c) (hs v))
    simpa only [iteratedFDeriv_two_apply,_root_.smul_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one] using! e

private theorem jets_controlled {x : E} {r : ℝ≥0} {v : ℝ → E → ℝ}
    (hv : Controlled α M (cylinder x r 1) (lower v))
    (hh : Controlled α M (cylinder x r 1)
      (fun p => fderiv ℝ (fderiv ℝ (v p.time)) p.space)) :
    Controlled α M (cylinder x r 1) (fun p =>
      (fderiv ℝ (v p.time) p.space, fderiv ℝ (fderiv ℝ (v p.time)) p.space)) := by
  constructor
  · intro p hp
    rw [Prod.norm_def]
    exact max_le ((norm_snd_le (lower v p)).trans (hv.1 _ hp)) (hh.1 _ hp)
  intro p q
  dsimp only [Set.domRestrict]
  rw [Prod.edist_eq]
  exact max_le ((le_max_right _ _).trans (hv.2 p q)) (hh.2 p q)

end

variable {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] {α : ℝ≥0}
local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "J" => ((EU →L[ℝ] ℝ) × (EU →L[ℝ] (EU →L[ℝ] ℝ)))

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
local notation "D" => (potentialDomain s e K U (α : ℝ))

/-- A single scalar observation of the recovered gradient and full Hessian
admits a smooth graph lift in the shift and the variation. -/
theorem exists_smooth_chart_recovery (L : EU ≃L[ℝ] V) (ha : 0 < α) (hl : α < 1)
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) (i : ↥s) (x : EU)
    {r R : ℝ≥0} (hr : r < R) (hm : MapsTo L (Metric.closedBall x (R : ℝ)) (K i))
    {χ : EU → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (l : J →L[ℝ] ℝ) :
    let P := ↥(cylinder x r 1)
    let G := holderGraph (Prod.fst : P × P → P) Prod.snd
      (fun q => dist q.1 q.2 ^ (α : ℝ))
    ∃ A : EU → ↥D →L[ℝ] ↥G, ContDiffAt ℝ ∞ A 0 ∧
      (∀ u, ContDiffAt ℝ ∞ (fun y : EU × ↥D => A y.1 y.2) (0,u)) ∧
      ∀ᶠ a in 𝓝 0, ∀ u (p : P),
        let w := fun z => potentialValue u ((e i).val.symm (L z),p.val.time)
        (A a u).val.1 p = l (recover χ a p.val.space
          (fderiv ℝ w p.val.space,fderiv ℝ (fderiv ℝ w) p.val.space)) := by
  intro P G
  let g := fun (u : ↥D) t z => potentialValue u ((e i).val.symm (L z),t)
  let W := fun (u : ↥D) (p : ParabolicPoint EU) =>
    (fderiv ℝ (g u p.time) p.space,fderiv ℝ (fderiv ℝ (g u p.time)) p.space)
  refine (exists_chart_real_jets (e := e) L ha hl ho hk i x hr hm).elim fun M hM => ?_
  have hW : ∀ u, Controlled α (M * ‖u‖₊) (cylinder x r 1) (W u) :=
    fun u => jets_controlled (v := g u) (hM u).1 (hM u).2
  have hs (p) (hp : p ∈ cylinder x r 1) (u : ↥D) :
      ContDiffAt ℝ 2 (g u p.time) p.space := by
    refine (exists_chart_trace (e := e) (α := α) L ho hk i x R hm).elim fun _ h => ?_
    exact (h u).2.elim fun _ hf => (hf.2 p (cylinder_mono hr.le le_rfl hp)).1
  have hlin (p) (hp : p ∈ cylinder x r 1) :=
    jets_linear (g := fun u => g u p.time) (hs p hp) (fun _ _ => rfl) (fun _ _ => rfl)
  exact exists_smooth_recovery x r hχ hc hl.le W hW
    (fun p hp => (hlin p hp).1) (fun p hp => (hlin p hp).2) l

end KAWA.LocalShift
