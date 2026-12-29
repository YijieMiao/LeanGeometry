module

public import CTNormal
import Mathlib.Tactic.Linarith

/-!
# The lower bound in Collins–Tosatti (3.2) off the poles

In a split chart, `J` includes the submanifold, `P` gives its coordinates,
and `N` gives the normal coordinates. The lower bound on the submanifold
is tested on its own tangent vectors. The conclusion is a matrix inequality
in the ambient chart. The regular locus on the submanifold is denoted by
`S`. Neither `S` nor the compact set about which we shrink must avoid one
another's boundaries. Extending the inequality as currents is separate.
-/

public section
noncomputable section
namespace KAWA.CT
open Matrix Set Filter
open scoped ContDiff Topology MatrixOrder ComplexOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "V" => (ι → ℂ)
local notation "W" => (κ → ℂ)
local notation "M" => Matrix ι ι ℂ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Collins–Tosatti (3.2), local bound on the regular locus. For the
remainder `g` of a smooth ambient metric weight, the tangential hypothesis
uses the Levi matrix of `f + g ∘ J`. One neighborhood works for all large
`A`. The constants do not depend on the tangential potential or its poles. -/
theorem exists_normal_extension
    (P : V →L[ℂ] W) (J : W →L[ℂ] V) (N : V →L[ℂ] E)
    (hJP : ∀ v, N v = 0 → J (P v) = v)
    {K U : Set V} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hKN : ∀ x ∈ K, N x = 0) {ε : ℝ} (hε : 0 < ε)
    {α Ω : V → M} (hα : ∀ x ∈ U, ContinuousAt α x ∧ (α x).IsHermitian)
    (hΩ : ∀ x ∈ U, ContinuousAt Ω x ∧ (Ω x).PosDef)
    {g : V → ℝ} (hg : ∀ x ∈ U, ContDiffAt ℝ 2 g x) :
    ∃ B : Set V, IsOpen B ∧ K ⊆ B ∧ B ⊆ U ∧ (∀ x ∈ B, J (P x) ∈ U) ∧
      ∀ᶠ A : ℝ in atTop, 0 < A ∧
        ∀ (S : Set W) (f : W → ℝ),
          (∀ y ∈ S, J y ∈ U → ContDiffAt ℝ 2 f y) →
          (∀ y ∈ S, J y ∈ U → ∀ w : W,
            3 * ε * lineValue (Ω (J y)) (J w) ≤ lineValue (α (J y)) (J w) +
              lineValue (levi (fun t ↦ f t + (g ∘ J) t) y) w) →
          ∀ x ∈ B, P x ∈ S →
            (2 * ε) • Ω x ≤ α x + levi (normalExtension P N f g A) x := by
  let Q := J.comp P
  let L := fun (c : ℝ) (x : V) (v : V) ↦
    lineValue (α x) v + lineValue (levi g x) v - c * ε * lineValue (Ω x) v
  let D := fun p : V × V ↦ L 2 p.1 p.2 - L 3 (Q p.1) (Q p.2)
  have hQ (x) (hx : N x = 0) : Q x = x := hJP x hx
  have hL (c : ℝ) {u v : V × V → V} {p : V × V}
      (hu : ContinuousAt u p) (hv : ContinuousAt v p) (hx : u p ∈ U) :
      ContinuousAt (fun z ↦ L c (u z) (v z)) p :=
    ((continuousAt_lineValue ((hα _ hx).1.comp hu) hv).add
      (continuousAt_lineValue ((continuousAt_levi (hg _ hx)).comp hu) hv)).sub
      (continuousAt_const.mul (continuousAt_lineValue ((hΩ _ hx).1.comp hu) hv))
  have hc (x : V) (hx : x ∈ K) (v : V) (_ : v ∈ Metric.sphere (0 : V) 1) :
      ContinuousAt D (x, v) := by
    have hu : (x, v).1 ∈ U := hKU hx
    have hq : (Q ∘ Prod.fst) (x, v) ∈ U := by
      rw [Function.comp_apply, hQ x (hKN x hx)]
      exact hu
    exact (hL 2 continuous_fst.continuousAt continuous_snd.continuousAt hu).sub
      (hL 3 (Q.continuous.comp continuous_fst).continuousAt
        (Q.continuous.comp continuous_snd).continuousAt hq)
  have hp (x : V) (hx : x ∈ K) (v : V) (hv : v ∈ Metric.sphere (0 : V) 1)
      (hn : N v = 0) : 0 < D (x, v) := by
    have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by
      rw [mem_sphere_zero_iff_norm.mp hv]
      exact one_ne_zero)
    have hw : 0 < lineValue (Ω x) v := (hΩ _ (hKU hx)).2.re_dotProduct_pos hv0
    simp only [D, hQ x (hKN x hx), hQ v hn, L]
    linarith only [mul_pos hε hw]
  obtain ⟨B, hB, hKB, hdom⟩ := exists_normal_domination N hK D hc hp
  let C := B ∩ U ∩ Q ⁻¹' U
  refine ⟨C, (hB.inter hU).inter (hU.preimage Q.continuous), ?_,
    fun _ h ↦ h.1.2, fun _ h ↦ h.2, ?_⟩
  · intro x hx
    exact ⟨⟨hKB hx, hKU hx⟩, show Q x ∈ U by rw [hQ x (hKN x hx)]; exact hKU hx⟩
  filter_upwards [hdom, eventually_gt_atTop (0 : ℝ)] with A hA ha
  refine ⟨ha, ?_⟩
  intro S f hf ht x hx hs
  have hu : x ∈ U := hx.1.2
  have hq : J (P x) ∈ U := hx.2
  have hfx := hf _ hs hq
  have hgc : ContDiffAt ℝ 2 (g ∘ J) (P x) :=
    (hg _ hq).comp _ (J.restrictScalars ℝ).contDiff.contDiffAt
  refine le_of_lineValue_le_sphere ((hΩ _ hu).2.isHermitian.smul (IsSelfAdjoint.all _))
    ((hα _ hu).2.add (isHermitian_leviMatrix (contDiffAt_normalExtension N hfx (hg _ hu)))) ?_
  intro v hv
  have hb := ht _ hs hq (P v)
  rw [levi_add hfx hgc, lineValue_add, lineValue_levi_comp J (hg _ hq)] at hb
  have hd := hA x hx.1.1 v hv
  simp only [D, L, Q, ContinuousLinearMap.comp_apply] at hd
  rw [lineValue_smul, lineValue_add, lineValue_levi_normalExtension N hfx (hg _ hu)]
  linarith only [hb, hd]

end KAWA.CT
