module

public import UniformGraph
import all SmoothDescent

/-!
# Operator norm smoothness for a linear family of graph elements

Enlarge the point set by the closed unit ball of the domain. Evaluation
on that ball gives a linear isometry into a single larger graph. Uniform
bounds on all parameter derivatives then give operator norm smoothness.
-/

public section
namespace LeanGeometry.holderGraph
open Set Filter
open scoped Topology ContDiff

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {P Q : Type*} {a b : Q → P} {d : Q → ℝ}
local notation "G" => (holderGraph a b d)
local notation "B" => {z : Z // ‖z‖ ≤ 1}
set_option maxHeartbeats 1000000
local notation "H" => (holderGraph (fun q : B × Q => (Prod.fst q,a (Prod.snd q)))
  (fun q : B × Q => (Prod.fst q,b (Prod.snd q))) (fun q : B × Q => d (Prod.snd q)))

private theorem operator_isometry :
    ∃ A : (Z →L[ℝ] ↥G) →ₗᵢ[ℝ] ↥H,
      ∀ (L : Z →L[ℝ] ↥G) (z : B) p, (A L).val.1 (z,p) = (L z.val).val.1 p := by
  have lift (L : Z →L[ℝ] ↥G) : ∃ y : ↥H,
      ∀ z : B, ∀ p, y.val.1 (z,p) = (L z.val).val.1 p := by
    have hb (z : B) := (norm_le_iff (L z.val) (norm_nonneg L)).mp
      ((L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg L) z.property))
    have h : ∃ y : ↥H, ∀ p : B × P, y.val.1 p = (L p.1.val).val.1 p.2 :=
      exists_of_bound (fun p : B × P => (L p.1.val).val.1 p.2)
        (fun p => (hb p.1).1 p.2) (fun q => (hb q.1).2 q.2)
    exact h.elim fun y hy => ⟨y,fun z p => hy (z,p)⟩
  choose A hA using lift
  have hn (L : Z →L[ℝ] ↥G) : ‖A L‖ = ‖L‖ := by
    have he (C : ℝ) (hc : 0 ≤ C) :
        ‖A L‖ ≤ C ↔ ∀ z : B, ‖L z.val‖ ≤ C := by
      rw [norm_le_iff _ hc]
      constructor
      · intro h z
        apply (norm_le_iff _ hc).mpr
        exact ⟨fun p => by rw [← hA]; exact h.1 (z,p),
          fun q => by rw [← hA,← hA]; exact h.2 (z,q)⟩
      intro h
      have hb (z : B) := (norm_le_iff _ hc).mp (h z)
      constructor
      · rintro ⟨z,p⟩
        rw [hA]
        exact (hb z).1 p
      · rintro ⟨z,q⟩
        simp only [hA]
        exact (hb z).2 q
    refine le_antisymm ((he _ (norm_nonneg _)).mpr (fun z =>
      (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg L) z.property))) ?_
    have hb := (he _ (norm_nonneg _)).mp le_rfl
    refine L.opNorm_le_bound' (norm_nonneg _) ?_
    intro z hz
    have h : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) hz.symm
    have hm : ‖‖z‖⁻¹ • z‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ h.ne']
    have hx : ‖L (‖z‖⁻¹ • z)‖ ≤ ‖A L‖ := hb ⟨_,hm⟩
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ h,mul_comm] at hx
    exact hx
  refine ⟨{ toFun := A, map_add' := ?_,map_smul' := ?_,norm_map' := hn },hA⟩
  · intro x y
    apply holderGraph.ext
    rintro ⟨z,p⟩
    change (A (x+y)).val.1 (z,p) = (A x).val.1 (z,p) + (A y).val.1 (z,p)
    rw [hA,hA,hA]
    rfl
  · intro c x
    apply holderGraph.ext
    rintro ⟨z,p⟩
    change (A (c • x)).val.1 (z,p) = c • (A x).val.1 (z,p)
    rw [hA,hA]
    rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

/-- Uniform estimates before choosing a unit input give smooth dependence
in operator norm. Only pointwise linearity is needed at the outset. -/
theorem exists_smooth_operator (ho : IsOpen U) (f : E → P → Z →ₗ[ℝ] ℝ)
    (hs : ∀ y ∈ U, ∀ p z, ContDiffAt ℝ ∞ (fun u => f u p z) y)
    (hb : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ U, ∀ z : Z,
      (∀ p, ‖iteratedFDeriv ℝ k (fun u => f u p z) y‖ ≤ C * ‖z‖) ∧
      (∀ q, ‖iteratedFDeriv ℝ k
        (fun u => (f u (a q) z - f u (b q) z) / d q) y‖ ≤ C * ‖z‖)) :
    ∃ A : E → Z →L[ℝ] ↥G, ∀ x ∈ U, ContDiffAt ℝ ∞ A x ∧
      ∀ z p, (A x z).val.1 p = f x p z := by
  have lift (x : E) : ∃ A : Z →L[ℝ] ↥G, x ∈ U → ∀ z p, (A z).val.1 p = f x p z := by
    by_cases hx : x ∈ U
    · obtain ⟨C,hC,h⟩ := hb 0
      simp only [norm_iteratedFDeriv_zero] at h
      have hz (z : Z) := exists_of_bound (a := a) (b := b) (d := d)
        (fun p => f x p z) (h x hx z).1 (h x hx z).2
      choose V hv using hz
      let L : Z →ₗ[ℝ] ↥G :=
        { toFun := V
          map_add' := by
            intro z w
            apply holderGraph.ext
            intro p
            change (V (z+w)).val.1 p = (V z).val.1 p + (V w).val.1 p
            rw [hv,hv,hv,map_add]
          map_smul' := by
            intro c z
            apply holderGraph.ext
            intro p
            change (V (c • z)).val.1 p = c • (V z).val.1 p
            rw [hv,hv,map_smul] }
      have hn (z : Z) : ‖L z‖ ≤ C * ‖z‖ := by
        apply (norm_le_iff _ (by positivity)).mpr
        change (∀ p, ‖(V z).val.1 p‖ ≤ _) ∧
          ∀ q, ‖((V z).val.1 (a q) - (V z).val.1 (b q)) / d q‖ ≤ _
        simp only [hv]
        exact h x hx z
      exact ⟨L.mkContinuous C hn,fun _ => hv⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose A hA using lift
  obtain ⟨T,hT⟩ := operator_isometry (Z := Z) (a := a) (b := b) (d := d)
  let g := fun x (p : B × P) => f x p.2 p.1.val
  have h : ∃ F : E → ↥H, ∀ x ∈ U, ContDiffAt ℝ ∞ F x ∧ ∀ i, (F x).val.1 i = g x i := by
    apply exists_smooth_of_uniform_bounds _ _ _ ho g (fun y hy p => hs y hy p.2 p.1.val)
    intro k
    obtain ⟨C,hC,h⟩ := hb k
    refine ⟨C,hC,?_⟩
    intro y hy
    constructor
    · rintro ⟨z,p⟩
      exact ((h y hy z.val).1 p).trans (mul_le_of_le_one_right hC z.property)
    · rintro ⟨z,q⟩
      exact ((h y hy z.val).2 q).trans (mul_le_of_le_one_right hC z.property)
  obtain ⟨F,hF⟩ := h
  refine ⟨A,fun x hx => ⟨smooth_of_isometric_comp T ?_, hA x hx⟩⟩
  apply (hF x hx).1.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hx] with y hy
  apply holderGraph.ext
  rintro ⟨z,p⟩
  rw [Function.comp_apply,hT,hA _ hy,(hF _ hy).2]

end LeanGeometry.holderGraph
