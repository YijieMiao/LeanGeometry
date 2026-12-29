module

public import RuledProjective
import Mathlib.Tactic.FinCases

/-!
# The closed incidence surface in ℙ¹ × ℙ²

For KAWA Example 3.16 the point to blow up is [0:0:1]. The incidence
relation identifies each point [X:Y:Z] off the center with the unique
direction [X:Y] and admits the full projective line over the center.
-/

public section
noncomputable section
namespace KAWA.Ruled
open Set Projectivization
open scoped LinearAlgebra.Projectivization Topology Manifold ContDiff
local notation "V" => (Fin 2 → ℂ)
local notation "W" => (Fin 3 → ℂ)
local notation "Q" => ℙ ℂ (Fin 2 → ℂ)
local notation "R" => ℙ ℂ (Fin 3 → ℂ)

/-- Pairs ([A:B],[X:Y:Z]) satisfying A Y = B X. -/
@[expose] def incidence : Set (Q × R) :=
  {p | p.1.rep 0 * p.2.rep 1 = p.1.rep 1 * p.2.rep 0}

abbrev Surface := ↥incidence

theorem incident_mk_iff (u : V) (v : W) (hu : u ≠ 0) (hv : v ≠ 0) :
    (mk ℂ u hu, mk ℂ v hv) ∈ incidence ↔ u 0 * v 1 = u 1 * v 0 := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep ℂ u hu
  obtain ⟨b,hb⟩ := exists_smul_eq_mk_rep ℂ v hv
  simp only [incidence, mem_ofPred_eq, ← ha, ← hb, Units.smul_def, Pi.smul_apply, smul_eq_mul]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (a : ℂ) (u 1), mul_right_inj' (mul_ne_zero a.ne_zero b.ne_zero)]

theorem closed_incidence : IsClosed incidence := by
  let D := {v : V // v ≠ 0}
  let E := {v : W // v ≠ 0}
  have hq := (isOpenQuotientMap_mk' (K := ℂ) («V» := V)).prodMap
    (isOpenQuotientMap_mk' (K := ℂ) («V» := W))
  rw [← hq.isQuotientMap.isClosed_preimage,
    show Prod.map (mk' ℂ) (mk' ℂ) ⁻¹' incidence =
      {x : D × E | x.1.val 0 * x.2.val 1 = x.1.val 1 * x.2.val 0} from
      Set.ext fun x ↦ incident_mk_iff _ _ _ _]
  have hl (i : Fin 2) : Continuous (fun x : D × E ↦ x.1.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have hr (i : Fin 3) : Continuous (fun x : D × E ↦ x.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  exact isClosed_eq ((hl 0).mul (hr 1)) ((hl 1).mul (hr 0))

instance instCompact : CompactSpace Surface := by
  let : CompactSpace Q := projective_compact 2
  let : CompactSpace R := projective_compact 3
  exact isCompact_iff_compactSpace.mp closed_incidence.isCompact

instance instHausdorff : T2Space Surface := by
  let : T2Space Q := projective_t2
  let : T2Space R := projective_t2
  infer_instance

@[expose] def base (x : Surface) : Q := x.val.1

@[expose] def blowdown (x : Surface) : R := x.val.2

theorem continuous_base : Continuous base := continuous_fst.comp continuous_subtype_val

theorem continuous_blowdown : Continuous blowdown := continuous_snd.comp continuous_subtype_val

@[expose] def center : R := mk ℂ ![0,0,1] (by simp)

/-- Inclusion of the exceptional curve, parametrized by the standard
Riemann sphere with its projective quotient homeomorphism. -/
@[expose] def exceptional (z : OnePoint ℂ) : Surface := by
  refine ⟨(Sphere.projectiveHomeomorph z,center),?_⟩
  generalize Sphere.projectiveHomeomorph z = p
  induction p using Projectivization.ind with
  | h u hu => simp [center,incident_mk_iff]

theorem exceptional_base (z : OnePoint ℂ) :
    base (exceptional z) = Sphere.projectiveHomeomorph z := rfl

theorem blowdown_exceptional (z : OnePoint ℂ) : blowdown (exceptional z) = center := rfl

theorem range_exceptional : range exceptional = blowdown ⁻¹' {center} := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact blowdown_exceptional z
  intro h
  exact ⟨Sphere.projectiveHomeomorph.symm (base x),
    Subtype.ext (Prod.ext (Sphere.projectiveHomeomorph.apply_symm_apply _) (Eq.symm h))⟩

theorem embedding_exceptional : Topology.IsClosedEmbedding exceptional := by
  have h : Continuous exceptional :=
    (Sphere.projectiveHomeomorph.continuous.prodMk (continuous_const (y := center))).subtype_mk _
  exact h.isClosedEmbedding (fun _ _ he ↦ Sphere.projectiveHomeomorph.injective (congrArg base he))

end KAWA.Ruled
