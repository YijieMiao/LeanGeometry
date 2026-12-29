module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Positivity after adding a transpose

The algebraic step in a Lamari-type test uses the M. Riesz extension theorem.
The correction is a single linear functional on the target of the test operator.
No topology or continuity of the correction is assumed or deduced.
-/

public section
namespace KAWA.Mass

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- If the kernel majorizes all tests, nonnegativity on its positive part
gives a correction by the transpose that works on the entire cone. -/
theorem exists_positive_transpose (s : PointedCone ℝ E) (D : E →ₗ[ℝ] F)
    (A : E →ₗ[ℝ] ℝ) (hmajor : ∀ y : E, ∃ x : E, D x = 0 ∧ x + y ∈ s)
    (h : ∀ x ∈ s, D x = 0 → 0 ≤ A x) :
    ∃ u : F →ₗ[ℝ] ℝ, ∀ x ∈ s, 0 ≤ A x + u (D x) := by
  obtain ⟨g, hagree, hpos⟩ := riesz_extension s (A.toPMap D.ker)
    (fun x hx => h x hx x.property) (fun y => by
      obtain ⟨x, hx, hxy⟩ := hmajor y
      exact ⟨⟨x, hx⟩, hxy⟩)
  have hker : D.ker ≤ (g - A).ker := by
    intro x hx
    exact sub_eq_zero.mpr (hagree ⟨x, hx⟩)
  let v := (D.ker.liftQ (g - A) hker).comp D.quotKerEquivRange.symm.toLinearMap
  obtain ⟨u, hu⟩ := v.exists_extend
  refine ⟨u, fun x hx => ?_⟩
  have hu' : u (D x) = g x - A x := by
    have hval := LinearMap.congr_fun hu (D.rangeRestrict x)
    change u (D x) =
      D.ker.liftQ (g - A) hker (D.quotKerEquivRange.symm ⟨D x, _⟩) at hval
    rw [D.quotKerEquivRange_symm_apply_image] at hval
    exact hval
  rw [hu', add_sub_cancel]
  exact hpos x hx

/-- A positive kernel element suffices when the conclusion is needed only
for positive tests dominated by some real multiple of that element.
One correction works simultaneously for every choice of test and bound. -/
theorem exists_bounded_transpose (s : PointedCone ℝ E) (D : E →ₗ[ℝ] F)
    (A : E →ₗ[ℝ] ℝ) (e : E) (he : D e = 0) (hes : e ∈ s)
    (h : ∀ x ∈ s, D x = 0 → 0 ≤ A x) :
    ∃ u : F →ₗ[ℝ] ℝ, ∀ x ∈ s, (∃ c : ℝ, c • e - x ∈ s) → 0 ≤ A x + u (D x) := by
  -- The lineality space of the cone of tests bounded below consists of
  -- precisely those tests bounded on both sides by multiples of e.
  let t : PointedCone ℝ E :=
    { carrier := {x | ∃ c : ℝ, c • e + x ∈ s}
      zero_mem' := ⟨0, by rw [zero_smul, add_zero]; exact s.zero_mem⟩
      add_mem' := by
        rintro x y ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨a + b, ?_⟩
        rw [add_smul, add_add_add_comm]
        exact s.add_mem ha hb
      smul_mem' := by
        rintro ⟨r, hr⟩ x ⟨a, ha⟩
        refine ⟨r * a, ?_⟩
        change (r * a) • e + r • x ∈ s
        rw [← smul_smul, ← smul_add]
        exact s.smul_mem hr ha }
  have hst : ∀ x ∈ s, x ∈ t := fun x hx => ⟨0, by rwa [zero_smul, zero_add]⟩
  have he' : e ∈ t.lineal := by
    exact PointedCone.mem_lineal.mpr ⟨hst e hes, ⟨1, by
      rw [one_smul, add_neg_cancel]
      exact s.zero_mem⟩⟩
  have hmajor : ∀ y : t.lineal, ∃ x : t.lineal, D x = 0 ∧ x + y ∈ s.comap t.lineal.subtype := by
    intro y
    obtain ⟨a, ha⟩ := (PointedCone.mem_lineal.mp y.property).1
    refine ⟨⟨a • e, t.lineal.smul_mem a he'⟩, ?_, ha⟩
    change D (a • e) = 0
    rw [map_smul, he, smul_zero]
  obtain ⟨u, hu⟩ := exists_positive_transpose (s.comap t.lineal.subtype)
    (D.domRestrict t.lineal) (A.domRestrict t.lineal) hmajor (fun x hx => h x hx)
  refine ⟨u, ?_⟩
  rintro x hx ⟨c, hc⟩
  have hx' : x ∈ t.lineal := PointedCone.mem_lineal.mpr
    ⟨hst x hx, ⟨c, by rwa [← sub_eq_add_neg]⟩⟩
  exact hu ⟨x, hx'⟩ hx

end KAWA.Mass
