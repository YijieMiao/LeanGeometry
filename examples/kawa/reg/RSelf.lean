module

public import RIntrinsic
public import CTNormalAnalytic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Tactic.FinCases

/-!
# The regular integral on the entire ambient manifold

Use the identity map as a resolution when the manifold is nonempty.
For the empty manifold the chart sum and the ambient integral both vanish.
-/

public section
noncomputable section
namespace KAWA.CT

open Set MeasureTheory IsManifold
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

local notation "Q" => (Fin n → ℂ)
local notation "J" => 𝓘(ℂ, Q)
local notation "F" => C^ω⟮J, X; J, X⟯

/-- The inverse of an ordinary manifold chart parametrizes its entire source. -/
theorem regularPart_univ : regularPart (n := n) n (univ : Set X) = univ := by
  apply eq_univ_of_forall
  intro x
  let e := chartAt Q x
  have hd := mdifferentiable_chart (I := J) x
  let p : RegularPatch (n := n) n (univ : Set X) :=
    { U := e.target
      W := e.source
      g := e.symm
      r := e
      open_U := e.open_target
      open_W := e.open_source
      image := by rw [univ_inter, e.symm_image_target_eq_source]
      inverse := fun _ hz ↦ e.right_inv hz
      hol := fun _ hz ↦ hd.2.mdifferentiableAt (e.open_target.mem_nhds hz)
      proj := fun _ hx ↦ hd.1.mdifferentiableAt (e.open_source.mem_nhds hx) }
  exact ⟨mem_univ x, mem_iUnion.mpr ⟨p, mem_chart_source _ _⟩⟩

/-- The chart compatibility of a closed form identifies its identity pullback. -/
theorem holomorphicPull_id (α : ↥(closedForms n X)) :
    holomorphicPull (ContMDiffMap.id : F) α = α := by
  apply closedForm_ext
  intro e z hz
  ext u
  have hu : u = ![u 0, u 1] := by funext i; fin_cases i <;> rfl
  have hx := e.val.map_target hz
  rw [hu, holomorphicPull_eval (ContMDiffMap.id : F) α e e hz hx]
  exact (α.property.2.2 e e z hz hx _ _).symm

variable [T2Space X] [CompactSpace X]

/-- The identity has empty exceptional locus and is holomorphic on every patch. -/
theorem overRegular_id [Nonempty X] :
    OverRegular (univ : Set X) (ContMDiffMap.id : F) ∅ id where
  image := range_id
  exceptional := IsAnalyticSubvariety.empty
  proper_set := empty_ne_univ
  forward := by rw [regularPart_univ]; exact mapsTo_univ _ _
  backward := by rw [compl_empty]; exact mapsTo_univ _ _
  left := fun _ _ ↦ rfl
  right := fun _ _ ↦ rfl
  inverse_hol := fun p z hz ↦ p.hol z hz

variable [PreconnectedSpace X]

/-- Two proper analytic subsets cannot cover the whole preconnected manifold. -/
theorem irreducible_univ : IsIrreducibleAnalyticSubvariety Q (univ : Set X) := by
  refine ⟨IsAnalyticSubvariety.univ, ?_⟩
  rintro ⟨A, B, ha, hb, hA, hB, hcov⟩
  obtain ⟨x, hxb, hxa⟩ := (dense_compl_analytic ha hA).inter_open_nonempty
    Bᶜ hb.isClosed.isOpen_compl (nonempty_compl.mpr hB)
  exact (show x ∈ A ∪ B by rw [← hcov]; exact mem_univ _).elim hxa hxb

/-- The intrinsic regular integral of a top power on the entire manifold
agrees with its signed integral against a Kähler background. -/
theorem regularIntegral_self {p : ↥(closedForms n X)} (hp : IsKahler p)
    (α : ↥(closedForms n X)) :
    regularIntegral n (univ : Set X) α = topPowerIntegral hp α := by
  cases isEmpty_or_nonempty X with
  | inl he =>
    have : IsEmpty (RegularPatch (n := n) n (univ : Set X)) :=
      ⟨fun q ↦ he.false (q.g 0)⟩
    simp only [regularIntegral, chartTotal, tsum_empty, topPowerIntegral, integral_of_isEmpty]
  | inr _ =>
    rw [integral_on_resolution hp α (overRegular_id (n := n) (X := X)), holomorphicPull_id]

end KAWA.CT
