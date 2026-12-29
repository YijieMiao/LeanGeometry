import UniAbelianTorus
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.Uni

assert_no_sorry KAWA.Uni.loopEquiv
#print axioms KAWA.Uni.loopEquiv
assert_no_sorry KAWA.Uni.loopProd
#print axioms KAWA.Uni.loopProd
assert_no_sorry KAWA.Uni.circleWinding
#print axioms KAWA.Uni.circleWinding
assert_no_sorry KAWA.Uni.torusWinding
#print axioms KAWA.Uni.torusWinding
assert_no_sorry KAWA.Uni.torus_loops_commute
#print axioms KAWA.Uni.torus_loops_commute
assert_no_sorry KAWA.Uni.torus_loops_infinite
#print axioms KAWA.Uni.torus_loops_infinite

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

example (e : X ≃ₜ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
  loopEquiv e x

example (x : X) (y : Y) : FundamentalGroup (X × Y) (x,y) ≃*
    FundamentalGroup X x × FundamentalGroup Y y := loopProd x y

example (z : Circle) : FundamentalGroup Circle z ≃* Multiplicative ℤ := circleWinding z

example (e : X ≃ₜ Circle × Circle) (x : X) :
    FundamentalGroup X x ≃* Multiplicative ℤ × Multiplicative ℤ :=
  torusWinding e x

example (e : X ≃ₜ Circle × Circle) (x : X) :
    Infinite (Path.Homotopic.Quotient x x) ∧
      ∀ γ δ : Path.Homotopic.Quotient x x, γ.trans δ = δ.trans γ :=
  ⟨torus_loops_infinite e x,torus_loops_commute e x⟩

end KAWA.Uni
