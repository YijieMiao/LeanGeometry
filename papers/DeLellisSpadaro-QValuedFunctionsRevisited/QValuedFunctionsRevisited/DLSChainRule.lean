module

public import QValuedFunctionsRevisited.MatchingTopology
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Permutation
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-! # Strong affine approximation and the collision condition in DLS Proposition 1.12

The metric remainder is the one in Definition 1.9(i). Part (ii) of that
definition additionally requires equal matrices on coincident values.
-/

public section
noncomputable section
namespace BoundaryMinimizers
open Asymptotics Filter Topology
attribute [local instance] matchingMetric
variable {X Y E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : ℕ}

/-- The unordered tuple with the indicated entries. -/
@[expose] def unorderedTuple {A : Type*} (a : Fin Q → A) : Sym A Q := ⟨List.ofFn a, by simp⟩

/-- De Lellis–Spadaro, Definition 1.9, with the value and the matching matrix of
each sheet specified at the base point. -/
@[expose] def HasQFDerivAt (f : X → Sym E Q) (a : Fin Q → E) (L : Fin Q → X →L[ℝ] E) (x : X) :
    Prop := f x = unorderedTuple a ∧ (∀ i j, a i = a j → L i = L j) ∧
    (fun y => matchingDist (f y) (unorderedTuple (fun i => a i + L i (y-x)))) =o[𝓝 x]
      (fun y => y - x)

/-- Equality of the intrinsic first-order distance estimate and differentiability of
some labeling at the base point. No smoothness of preassigned sheets is required. -/
theorem hasQFDerivAt_iff_selection {f : X → Sym E Q} {a : Fin Q → E}
    {L : Fin Q → X →L[ℝ] E} {x : X} :
    HasQFDerivAt f a L x ↔ (∀ i j, a i = a j → L i = L j) ∧
      ∃ b : X → Fin Q → E, (∀ y, unorderedTuple (b y) = f y) ∧
        b x = a ∧ ∀ i, HasFDerivAt (fun y => b y i) (L i) x := by
  classical
  let A (y : X) (i : Fin Q) := a i + L i (y-x)
  constructor
  · rintro ⟨hx,hcoll,hsmall⟩
    have hopt (y : X) : ∃ b : Fin Q → E, unorderedTuple b = f y ∧
        pairingCost b (A y) = matchingDist (f y) (unorderedTuple (A y)) := by
      let s := unorderedTuple (A y)
      obtain ⟨q,hq⟩ := enumeration_perm ((ofFn_sheets s).symm : _ = (List.ofFn (sheets s) : Multiset E))
      obtain ⟨p,hp⟩ := matchingDist_attained s (f y)
      refine ⟨sheets (f y) ∘ (q.trans p), Subtype.ext ((Multiset.coe_eq_coe.mpr
        (Equiv.Perm.ofFn_comp_perm (q.trans p) _)).trans (ofFn_sheets _)), ?_⟩
      calc
        _ = pairingCost (A y) (sheets (f y) ∘ (q.trans p)) := dist_comm _ _
        _ = pairingCost (sheets s) (sheets (f y) ∘ p) := by
          change sheets s ∘ ⇑q = A y at hq
          rw [← hq]
          exact pairingCost_relabel (sheets s) (sheets (f y) ∘ p) q
        _ = _ := (pairingCost_eq _ _).trans (hp.symm.trans (matchingDist_comm ..))
    choose b hb hcost using hopt
    have hle (y) (i) : dist (b y i) (A y i) ≤ matchingDist (f y) (unorderedTuple (A y)) :=
      (PiLp.dist_apply_le (WithLp.toLp 2 (b y)) (WithLp.toLp 2 (A y)) i).trans_eq (hcost y)
    have hax : A x = a := by funext i; simp [A]
    have hbase : b x = a := by
      funext i
      apply dist_le_zero.mp
      simpa [hax,hx,matchingDist_self] using hle x i
    refine ⟨hcoll, b, hb, hbase, fun i => HasFDerivAt.of_isLittleO ?_⟩
    apply isLittleO_iff.mpr
    intro ε hε
    filter_upwards [hsmall.bound hε] with y hy
    rw [hbase]
    calc
      _ = dist (b y i) (A y i) := by simp only [A, dist_eq_norm, sub_add_eq_sub_sub]
      _ ≤ _ := hle y i
      _ ≤ _ := (le_abs_self _).trans hy
  · rintro ⟨hcoll,b,hb,hbase,hd⟩
    refine ⟨(hb x).symm.trans (congrArg unorderedTuple hbase), hcoll, ?_⟩
    let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin Q => E)).symm.toContinuousLinearMap
    have h := (T.hasFDerivAt.comp x (hasFDerivAt_pi.mpr hd)).isLittleO
    apply isLittleO_iff.mpr
    intro ε hε
    filter_upwards [h.bound hε] with y hy
    change ‖matchingDist (f y) (unorderedTuple (A y))‖ ≤ _
    have hnn : 0 ≤ matchingDist (f y) (unorderedTuple (A y)) := (show 0 ≤ dist (f y) (unorderedTuple (A y)) from dist_nonneg)
    rw [Real.norm_of_nonneg hnn]
    refine (matchingDist_le_pairingCost _ _ (a := b y) (b := A y)
      (congrArg Subtype.val (hb y)) rfl).trans ?_
    convert hy using 1
    rw [pairingCost,dist_eq_norm]
    congr 1
    apply WithLp.ofLp_injective 2
    funext i
    change b y i - (a i + L i (y-x)) = b y i - b x i - L i (y-x)
    rw [hbase,sub_add_eq_sub_sub]

/-- Part (i) of DLS Proposition 1.12, arbitrary differentiable source coordinate map. -/
theorem HasQFDerivAt.comp {f : X → Sym E Q} {a : Fin Q → E} {L : Fin Q → X →L[ℝ] E}
    {φ : Y → X} {M : Y →L[ℝ] X} {y : Y} (hf : HasQFDerivAt f a L (φ y))
    (hφ : HasFDerivAt φ M y) : HasQFDerivAt (f ∘ φ) a (fun i => (L i).comp M) y := by
  obtain ⟨hc,b,hb,hx,hd⟩ := hasQFDerivAt_iff_selection.mp hf
  exact hasQFDerivAt_iff_selection.mpr ⟨fun i j h => congrArg (·.comp M) (hc _ _ h),
    b ∘ φ, fun z => hb _, hx, fun i => (hd i).comp y hφ⟩

/-- Corrected part (ii) of DLS Proposition 1.12. Whenever the outer map merges
distinct values, the displayed first-order matrices have to agree there. -/
theorem HasQFDerivAt.map {f : X → Sym E Q} {a : Fin Q → E} {L : Fin Q → X →L[ℝ] E}
    {x : X} (hf : HasQFDerivAt f a L x) {Ψ : X × E → F} {D : Fin Q → (X × E) →L[ℝ] F}
    (hΨ : ∀ i, HasFDerivAt Ψ (D i) (x,a i))
    (hc : ∀ i j, Ψ (x,a i) = Ψ (x,a j) →
      (D i).comp ((ContinuousLinearMap.id ℝ X).prod (L i)) =
        (D j).comp ((ContinuousLinearMap.id ℝ X).prod (L j))) :
    HasQFDerivAt (fun y => (f y).map (fun v => Ψ (y,v))) (fun i => Ψ (x,a i))
      (fun i => (D i).comp ((ContinuousLinearMap.id ℝ X).prod (L i))) x := by
  obtain ⟨_,b,hb,hx,hd⟩ := hasQFDerivAt_iff_selection.mp hf
  refine hasQFDerivAt_iff_selection.mpr ⟨hc, fun y i => Ψ (y,b y i), fun y => ?_, ?_, fun i => ?_⟩
  · rw [← hb y]
    apply Subtype.ext
    change (List.ofFn (fun i => Ψ (y,b y i)) : Multiset F) = Multiset.map (fun v => Ψ (y,v)) (List.ofFn (b y) : Multiset E)
    simp [List.ofFn_comp']
    exact List.Perm.refl _
  · funext i
    simp only [hx]
  · have h := hΨ i
    rw [← hx] at h
    exact h.comp x ((hasFDerivAt_id x).prodMk (hd i))

/-- The output collision condition is necessary and sufficient for the
specific derivative formula (1.16) to satisfy the strong definition. -/
theorem HasQFDerivAt.map_iff {f : X → Sym E Q} {a : Fin Q → E} {L : Fin Q → X →L[ℝ] E}
    {x : X} (hf : HasQFDerivAt f a L x) {Ψ : X × E → F} {D : Fin Q → (X × E) →L[ℝ] F}
    (hΨ : ∀ i, HasFDerivAt Ψ (D i) (x,a i)) :
    HasQFDerivAt (fun y => (f y).map (fun v => Ψ (y,v))) (fun i => Ψ (x,a i))
      (fun i => (D i).comp ((ContinuousLinearMap.id ℝ X).prod (L i))) x ↔
    ∀ i j, Ψ (x,a i) = Ψ (x,a j) →
      (D i).comp ((ContinuousLinearMap.id ℝ X).prod (L i)) =
        (D j).comp ((ContinuousLinearMap.id ℝ X).prod (L j)) :=
  ⟨fun h => h.2.1, hf.map hΨ⟩

/-- Part (iii) of DLS Proposition 1.12. Applying the derivative of the symmetric
function to the tuple of sheet differentials gives formula (1.17). -/
theorem HasQFDerivAt.symmetric_comp {f : X → Sym E Q} {a : Fin Q → E} {L : Fin Q → X →L[ℝ] E}
    {x : X} (hf : HasQFDerivAt f a L x) {G : (Fin Q → E) → F} {D : (Fin Q → E) →L[ℝ] F}
    (hsym : ∀ v (p : Equiv.Perm (Fin Q)), G (v ∘ p) = G v) (hG : HasFDerivAt G D a) :
    HasFDerivAt (fun y => G (sheets (f y))) (D.comp (ContinuousLinearMap.pi L)) x := by
  obtain ⟨_,b,hb,hx,hd⟩ := hasQFDerivAt_iff_selection.mp hf
  rw [← hx] at hG
  apply (hG.comp x (hasFDerivAt_pi.mpr hd)).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro y
  obtain ⟨p,hp⟩ := enumeration_perm ((congrArg Subtype.val (hb y)).trans (ofFn_sheets _).symm)
  change sheets (f y) ∘ ⇑p = b y at hp
  exact ((congrArg G hp).symm.trans (hsym _ _)).symm

/-- The two real sheets of the map in the counterexample are zero and the identity. -/
theorem zero_id_has_no_q_derivative :
    ¬ ∃ (a : Fin 2 → ℝ) (L : Fin 2 → ℝ →L[ℝ] ℝ),
      HasQFDerivAt (fun t : ℝ => unorderedTuple ![0,t]) a L 0 := by
  rintro ⟨a,L,h⟩
  obtain ⟨hc,b,hb,hx,hd⟩ := hasQFDerivAt_iff_selection.mp h
  have pair (t : ℝ) : b t 0 = 0 ∧ b t 1 = t ∨ b t 0 = t ∧ b t 1 = 0 := by
    have hp := Multiset.coe_eq_coe.mp (congrArg Subtype.val (hb t))
    change (List.ofFn (b t)).Perm (List.ofFn ![0,t]) at hp
    simpa [List.ofFn_succ, List.perm_pair] using hp
  have hzero : b 0 0 = 0 ∧ b 0 1 = 0 := by simpa using pair 0
  have hL : L 0 = L 1 := hc 0 1 (by rw [← hx, hzero.1, hzero.2])
  have hdif : HasFDerivAt (fun t => b t 0 - b t 1) (0 : ℝ →L[ℝ] ℝ) 0 := by
    simpa only [Pi.sub_def,hL,sub_self] using (hd 0).sub (hd 1)
  have hnorm (t : ℝ) : ‖b t 0 - b t 1‖ = ‖t‖ := by
    obtain ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ := pair t <;> simp [h₀,h₁]
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ‖t‖ ≤ (1/2 : ℝ) * ‖t‖ := by
    filter_upwards [hdif.isLittleO.bound (by norm_num : 0 < (1/2 : ℝ))] with t ht
    simpa [hzero.1,hzero.2,hnorm] using ht
  have hpos := (hsmall.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).and self_mem_nhdsWithin
  obtain ⟨t,ht,hp⟩ := hpos.exists
  have : 0 < ‖t‖ := norm_pos_iff.mpr (ne_of_gt hp)
  linarith

/-- The constant pair ⟦0⟧+⟦1⟧ and the smooth outer map (t,v) ↦ tv satisfy all
printed hypotheses of DLS Proposition 1.12(ii). Their two images have no
derivative satisfying Definition 1.9 at the origin. -/
theorem dls_chainRule_ii_counterexample :
    let f : ℝ → Sym ℝ 2 := fun _ => unorderedTuple ![0,1]
    let Ψ : ℝ × ℝ → ℝ := fun p => p.1 * p.2
    HasQFDerivAt f ![0,1] (fun _ => 0) 0 ∧ Differentiable ℝ Ψ ∧
      ¬ ∃ (a : Fin 2 → ℝ) (L : Fin 2 → ℝ →L[ℝ] ℝ),
        HasQFDerivAt (fun t => (f t).map (fun v => Ψ (t,v))) a L 0 := by
  dsimp only
  refine ⟨hasQFDerivAt_iff_selection.mpr ⟨fun _ _ _ => rfl,
    fun _ => ![0,1], fun _ => rfl, rfl, fun i => hasFDerivAt_const _ _⟩, by fun_prop, ?_⟩
  convert zero_id_has_no_q_derivative using 1
  have hmap (t : ℝ) : (unorderedTuple ![(0:ℝ),1]).map (fun v => t*v) = unorderedTuple ![0,t] := by
    apply Subtype.ext
    simp [unorderedTuple, List.ofFn_succ, Sym.map]
  simp_rw [hmap]

end BoundaryMinimizers
