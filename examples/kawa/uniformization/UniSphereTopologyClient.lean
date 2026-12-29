import UniSphereTopology
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.Uni

assert_no_sorry KAWA.Uni.sphere_cover_section
#print axioms KAWA.Uni.sphere_cover_section
assert_no_sorry KAWA.Uni.sphere_simplyConnected
#print axioms KAWA.Uni.sphere_simplyConnected
assert_no_sorry KAWA.Uni.sphere_of_homeomorph
#print axioms KAWA.Uni.sphere_of_homeomorph

variable {Y : Type*} [TopologicalSpace Y]

example {p : Y → OnePoint ℂ} (hp : IsCoveringMap p) (y : Y)
    (hy : p y = ((1 : ℂ) : OnePoint ℂ)) :
    ∃ s : C(OnePoint ℂ,Y), s ((1 : ℂ) : OnePoint ℂ) = y ∧ Function.RightInverse s p :=
  sphere_cover_section hp y hy

example : SimplyConnectedSpace (OnePoint ℂ) := sphere_simplyConnected

example (e : Y ≃ₜ OnePoint ℂ) : SimplyConnectedSpace Y := sphere_of_homeomorph e

example (e : Y ≃ₜ OnePoint ℂ) (x y : Y) (p q : Path x y) : Path.Homotopic p q := by
  let : SimplyConnectedSpace Y := sphere_of_homeomorph e
  exact SimplyConnectedSpace.paths_homotopic p q

end KAWA.Uni
