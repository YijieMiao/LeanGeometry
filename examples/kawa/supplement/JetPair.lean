module

public import JetFields
public import Suffix

/-!
# Bounds for the next spatial derivative system

In the local induction for Tosatti, KAWA, Theorem 3.11 the next field
is the pair of the present field and its spatial derivative. The symbol
and the auxiliary variable are simply restricted and translated. Product
norms are maxima, so there is no loss in the bound for the new field.
-/

public section
noncomputable section
namespace KAWA.OpenDomain

open Set KAWA.Cutoff
open scoped Matrix.Norms.Elementwise NNReal
open DifferentialGeometry.Analysis.Schauder

set_option maxHeartbeats 400000

variable {ι : Type*} [Fintype ι]
local notation "EU" => EuclideanSpace ℝ ι
variable {x : EuclideanSpace ℝ ι} {R T d B C L : ℝ≥0}
  {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z]

private theorem half_sub (hR : 0 < R) :
    {p ∈ cylinder x (R / 2) T | (d : ℝ) ≤ p.time} ⊆ cylinder x R T :=
  fun _ hp ↦ cylinder_mono (x := x) (T := T) (half_le_self hR.le) le_rfl hp.1

/-- Restrict the symbol to the smaller ball and rebase its time interval.
Both the compact family and the Lipschitz bound are unchanged. -/
theorem SymbolBounds.suffix_half {K : Set (Matrix ι ι ℝ)} {a : ℝ → EU → Matrix ι ι ℝ}
    (ha : SymbolBounds K L (cylinder x R T) a) (hd : d < T) (hR : 0 < R) :
    SymbolBounds K L (cylinder x (R / 2) (T - d)) (fun t ↦ a ((d : ℝ) + t)) := by
  let P := fun p : ParabolicPoint EU ↦ parabolicPoint ((d : ℝ) + p.time) p.space
  have hp' : MapsTo P (cylinder x (R / 2) (T - d))
      {p ∈ cylinder x (R / 2) T | (d : ℝ) ≤ p.time} :=
    suffix_cylinder_mapsTo hd
  have hs : {p ∈ cylinder x (R / 2) T | (d : ℝ) ≤ p.time} ⊆ cylinder x R T :=
    half_sub (x := x) (d := d) (T := T) hR
  exact ⟨fun p hp ↦ ha.mem (P p) (hs (hp' hp)),
    fun p hp ↦ ha.norm (P p) (hs (hp' hp)),
    suffix_lipschitz (x := x) (R := R / 2) hd (ha.lip.mono hs)⟩

/-- The norm estimate holds for the totalized Fréchet derivative. If the
pair is differentiable, both projections are differentiable and the
operator norm is exactly the maximum of their two norms. -/
private theorem paired_deriv {f : EU → F} {z : EU}
    (hf : ‖fderiv ℝ f z‖ ≤ B) (hh : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C) :
    ‖fderiv ℝ (fun u ↦ (f u, fderiv ℝ f u)) z‖ ≤ (max B C : ℝ≥0) := by
  by_cases h : DifferentiableAt ℝ (fun u ↦ (f u, fderiv ℝ f u)) z
  · have h₁ : DifferentiableAt ℝ f z := h.fst
    have h₂ : DifferentiableAt ℝ (fderiv ℝ f) z := h.snd
    rw [h₁.fderiv_prodMk h₂, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    exact max_le_max hf hh
  rw [fderiv_zero_of_not_differentiableAt h,norm_zero]
  exact NNReal.coe_nonneg _

/-- Advance the spatial derivative induction using only the derivative
Lipschitz and Hessian estimates on the restricted domain. -/
theorem JetBounds.suffix_pair {G : ℝ → EU → F} {y : ℝ → EU → Z}
    (hg : JetBounds B (cylinder x R T) G y) (hd : d < T) (hR : 0 < R)
    (hl : LipschitzOnWith C (fun p ↦ fderiv ℝ (G p.time) p.space)
      {p ∈ cylinder x (R / 2) T | (d : ℝ) ≤ p.time})
    (hh : ∀ p ∈ {p ∈ cylinder x (R / 2) T | (d : ℝ) ≤ p.time},
      ‖fderiv ℝ (fderiv ℝ (G p.time)) p.space‖ ≤ C) :
    JetBounds (max B C) (cylinder x (R / 2) (T - d))
      (fun t z ↦ (G ((d : ℝ) + t) z, fderiv ℝ (G ((d : ℝ) + t)) z))
      (fun t ↦ y ((d : ℝ) + t)) := by
  let P := fun p : ParabolicPoint EU ↦ parabolicPoint ((d : ℝ) + p.time) p.space
  have hp' : MapsTo P (cylinder x (R / 2) (T - d))
      {p ∈ cylinder x (R / 2) T | (d : ℝ) ≤ p.time} :=
    suffix_cylinder_mapsTo hd
  have hs : {p ∈ cylinder x (R / 2) T | (d : ℝ) ≤ p.time} ⊆ cylinder x R T :=
    half_sub (x := x) (d := d) (T := T) hR
  refine ⟨?_,?_,suffix_lipschitz (x := x) (R := R / 2) hd ((hg.lip.mono hs).prodMk hl),?_,
    (suffix_lipschitz (x := x) (R := R / 2) hd (hg.auxLip.mono hs)).weaken (le_max_left _ _)⟩
  · intro p hp
    have h := hs (hp' hp)
    rw [Prod.norm_def]
    exact (max_le (hg.norm (P p) h) (hg.deriv (P p) h)).trans
      (NNReal.coe_le_coe.mpr (le_max_left _ _))
  · intro p hp
    have h := hp' hp
    exact paired_deriv (f := G (P p).time) (z := p.space) (B := B) (C := C)
      (hg.deriv (P p) (hs h)) (hh (P p) h)
  · intro p hp
    exact (hg.aux (P p) (hs (hp' hp))).trans
      (NNReal.coe_le_coe.mpr (le_max_left _ _))

end KAWA.OpenDomain
