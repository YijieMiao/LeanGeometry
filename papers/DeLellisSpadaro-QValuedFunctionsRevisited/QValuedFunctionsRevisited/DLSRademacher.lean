module

public import QValuedFunctionsRevisited.DLSChainRule
public import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

/-! # Rademacher's theorem for Q-valued maps

For a fixed tuple the distinct values have a positive separation. Countably
many families of small balls and equality patterns consequently cover the
argument into sets on which each sheet is Lipschitz. On each such set, extend
the representatives to ordinary Lipschitz functions. The nonnegative distance
from their unordered tuple to the original map has derivative zero wherever
it vanishes and is differentiable.
-/

public section
noncomputable section
namespace BoundaryMinimizers
open Asymptotics Filter Topology Set MeasureTheory Metric
open scoped NNReal
attribute [local instance] matchingMetric

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : ℕ} [NeZero Q]

private abbrev BlockIndex (Q : ℕ) := ℚ × (Fin Q → ℕ) × (Fin Q → Fin Q)

private def sheetBlock (f : X → Sym E Q) (Ω : Set X) (k : BlockIndex Q) : Set X :=
  {x | x ∈ Ω ∧ (∀ i, dist (sheets (f x) i) (TopologicalSpace.denseSeq E (k.2.1 i)) < (k.1 : ℝ)) ∧
    (∀ i j, sheets (f x) i ≠ sheets (f x) j → 4 * (k.1 : ℝ) < dist (sheets (f x) i) (sheets (f x) j)) ∧
    (∀ i, sheets (f x) (k.2.2 i) = sheets (f x) i) ∧
    (∀ i j, sheets (f x) i = sheets (f x) j → k.2.2 i = k.2.2 j)}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private theorem mem_some_sheetBlock (f : X → Sym E Q) {Ω : Set X} {x : X} (hx : x ∈ Ω) :
    ∃ k, x ∈ sheetBlock f Ω k := by
  classical
  let a := sheets (f x)
  let gap (u : Fin Q × Fin Q) := if a u.1 = a u.2 then (1 : ℝ) else dist (a u.1) (a u.2) / 4
  have hgap (u) : 0 < gap u := by
    unfold gap
    split_ifs with h
    · norm_num
    · exact div_pos (dist_pos.mpr h) (by norm_num)
  obtain ⟨u,hu⟩ := Finite.exists_min gap
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (hgap u)
  choose c hc using fun i => (TopologicalSpace.denseRange_denseSeq E).exists_dist_lt (a i) hr
  refine ⟨(r,c,fun i => Function.invFun a (a i)),hx,hc,?_,fun _ => Function.apply_invFun_apply,?_⟩
  · intro i j hij
    have h := hr'.trans_le (hu (i,j))
    change a i ≠ a j at hij
    simp [gap,hij] at h
    change 4 * (r : ℝ) < dist (a i) (a j)
    linarith
  · intro i j h
    exact congrArg (Function.invFun a) h

omit [NormedSpace ℝ X] [NeZero Q] in
private theorem lipschitzOnWith_sheetBlock {f : X → Sym E Q} {Ω : Set X} {K : ℝ≥0}
    (hf : LipschitzOnWith K f Ω) (k : BlockIndex Q) (i : Fin Q) :
    LipschitzOnWith K (fun x => sheets (f x) i) (sheetBlock f Ω k) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  obtain ⟨p,hp⟩ := matchingDist_attained (f x) (f y)
  have hbound : dist (sheets (f x) i) (sheets (f y) (p i)) ≤ matchingDist (f x) (f y) := by
    have h := PiLp.dist_apply_le (WithLp.toLp 2 (sheets (f x))) (WithLp.toLp 2 (sheets (f y) ∘ p)) i
    exact h.trans_eq ((pairingCost_eq _ _).trans hp.symm)
  refine le_trans ?_ (hf.dist_le_mul _ hx.1 _ hy.1)
  change _ ≤ matchingDist (f x) (f y)
  by_cases h : sheets (f y) i = sheets (f y) (p i)
  · rw [h]
    exact hbound
  · have hsep := hy.2.2.1 i (p i) h
    have hxy := dist_triangle_right (sheets (f x) i) (sheets (f y) i) (TopologicalSpace.denseSeq E (k.2.1 i))
    have hx' := hx.2.1 i
    have hy' := hy.2.1 i
    have htri := dist_triangle_left (sheets (f y) i) (sheets (f y) (p i)) (sheets (f x) i)
    linarith

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]

omit [NeZero Q] in
private theorem ae_hasQFDerivAt_on_block {f : X → Sym E Q} {Ω : Set X} {K : ℝ≥0}
    (hΩ : IsOpen Ω) (hf : LipschitzOnWith K f Ω) (k : BlockIndex Q) :
    ∀ᵐ x ∂μ, x ∈ sheetBlock f Ω k →
      ∃ (a : Fin Q → E) (L : Fin Q → X →L[ℝ] E), HasQFDerivAt f a L x := by
  classical
  choose g hg he using fun i => (lipschitzOnWith_sheetBlock hf k i).extend_finite_dimension
  let b (x : X) (i : Fin Q) := g (k.2.2 i) x
  let G (x : X) := unorderedTuple (b x)
  have hG_eq {x} (hx : x ∈ sheetBlock f Ω k) : G x = f x := by
    have hb : b x = sheets (f x) := funext fun i =>
      (he (k.2.2 i) hx).symm.trans (hx.2.2.2.1 i)
    exact Subtype.ext ((congrArg (fun v => (List.ofFn v : Multiset E)) hb).trans (ofFn_sheets _))
  have hb_lip : LipschitzWith (lipschitzExtensionConstant E * K) b :=
    fun x y => edist_pi_le_iff.mpr fun i => hg (k.2.2 i) x y
  have hG_lip := forgetLabels_lipschitz.comp ((PiLp.lipschitzWith_toLp 2 (fun _ : Fin Q => E)).comp hb_lip)
  let δ (x : X) := dist (f x) (G x)
  have hδ_lip := LipschitzWith.dist.comp_lipschitzOnWith (hf.prodMk hG_lip.lipschitzOnWith)
  have hae : ∀ᵐ x ∂μ, x ∈ Ω → DifferentiableWithinAt ℝ δ Ω x :=
    hδ_lip.ae_differentiableWithinAt_of_mem
  have hgd : ∀ i, ∀ᵐ x ∂μ, DifferentiableAt ℝ (g i) x := fun i => (hg i).ae_differentiableAt
  filter_upwards [hae,ae_all_iff.mpr hgd] with x hδ hd hx
  have hz : δ x = 0 := dist_eq_zero.mpr (hG_eq hx).symm
  have hmin : IsLocalMin δ x := Eventually.of_forall fun y => hz.trans_le (dist_nonneg (x := f y) (y := G y))
  have hder := ((hδ hx.1).differentiableAt (hΩ.mem_nhds hx.1)).hasFDerivAt
  rw [hmin.fderiv_eq_zero] at hder
  have hsmall : δ =o[𝓝 x] (fun y => y-x) := by simpa [hz] using hder.isLittleO
  let L (i : Fin Q) := fderiv ℝ (g (k.2.2 i)) x
  have hc : ∀ i j, b x i = b x j → L i = L j := by
    intro i j hij
    have eqv (i) : b x i = sheets (f x) i := (he (k.2.2 i) hx).symm.trans (hx.2.2.2.1 i)
    exact congrArg (fun u => fderiv ℝ (g u) x) (hx.2.2.2.2 i j ((eqv i).symm.trans (hij.trans (eqv j))))
  have hq : HasQFDerivAt G (b x) L x := hasQFDerivAt_iff_selection.mpr
    ⟨hc,b,fun _ => rfl,rfl,fun i => (hd (k.2.2 i)).hasFDerivAt⟩
  refine ⟨b x,L,(hG_eq hx).symm,hc,?_⟩
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [hsmall.bound (half_pos hε),hq.2.2.bound (half_pos hε)] with y hδy hGy
  let A := unorderedTuple (fun i => b x i + L i (y-x))
  change ‖matchingDist (f y) A‖ ≤ _
  change ‖matchingDist (G y) A‖ ≤ _ at hGy
  have nn (s t : Sym E Q) : 0 ≤ matchingDist s t := (show 0 ≤ dist s t from dist_nonneg)
  rw [Real.norm_of_nonneg (nn _ _)]
  rw [Real.norm_of_nonneg (nn _ _)] at hGy
  rw [Real.norm_of_nonneg (show 0 ≤ δ y from dist_nonneg)] at hδy
  have htri : matchingDist (f y) A ≤ δ y + matchingDist (G y) A := dist_triangle (f y) (G y) A
  linarith

/-- De Lellis–Spadaro Theorem 1.13. A Lipschitz Q-valued map on an open subset
of a finite-dimensional real normed space admits a strong affine approximation
almost everywhere for Lebesgue measure (or any additive Haar measure). -/
theorem ae_hasQFDerivAt_of_lipschitzOnWith {f : X → Sym E Q} {Ω : Set X} {K : ℝ≥0}
    (hΩ : IsOpen Ω) (hf : LipschitzOnWith K f Ω) :
    ∀ᵐ x ∂μ, x ∈ Ω →
      ∃ (a : Fin Q → E) (L : Fin Q → X →L[ℝ] E), HasQFDerivAt f a L x := by
  filter_upwards [ae_all_iff.mpr (fun k => ae_hasQFDerivAt_on_block (μ := μ) hΩ hf k)] with x h hx
  obtain ⟨k,hk⟩ := mem_some_sheetBlock f hx
  exact h k hk

end BoundaryMinimizers
