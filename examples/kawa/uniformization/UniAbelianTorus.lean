module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Homotopy.Product
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # The two integral windings of an arbitrary topological torus

No compatibility with a chosen complex structure is used in this step.
The projections on path classes identify the product, and each circle
factor is computed by the winding number isomorphism.
-/

public section
noncomputable section
namespace KAWA.Uni

open Path.Homotopic
set_option maxHeartbeats 900000

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private def paths (x : X) : FundamentalGroup X x ≃ Path.Homotopic.Quotient x x where
  toFun := FundamentalGroup.toPath
  invFun := FundamentalGroup.fromPath
  left_inv _ := rfl
  right_inv _ := rfl

/-- Loop classes transported by a homeomorphism preserve the fundamental group law. -/
@[expose] def loopEquiv (e : X ≃ₜ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) where
  toFun := FundamentalGroup.map ⟨e,e.continuous⟩ x
  invFun := FundamentalGroup.mapOfEq (⟨e.symm,e.symm.continuous⟩ : C(Y, X)) (e.symm_apply_apply x)
  map_mul' := map_mul _
  left_inv := by
    intro a
    rw [FundamentalGroup.mapOfEq_apply]
    apply (paths _).injective
    change (((a.toPath.map ⟨e,e.continuous⟩).map ⟨e.symm,e.symm.continuous⟩).cast (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm) = a.toPath
    generalize a.toPath = p
    induction p using Path.Homotopic.Quotient.ind with
    | mk γ =>
      apply congrArg Path.Homotopic.Quotient.mk
      ext t
      exact e.symm_apply_apply _
  right_inv := by
    intro a
    rw [FundamentalGroup.mapOfEq_apply]
    apply (paths _).injective
    change (((a.toPath.map ⟨e.symm,e.symm.continuous⟩).cast (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm).map
      ⟨e,e.continuous⟩) = a.toPath
    generalize a.toPath = p
    induction p using Path.Homotopic.Quotient.ind with
    | mk γ =>
      apply congrArg Path.Homotopic.Quotient.mk
      ext t
      exact e.apply_symm_apply _

@[expose] def loopProd (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x,y) ≃* FundamentalGroup X x × FundamentalGroup Y y where
  toFun a := (FundamentalGroup.fromPath (projLeft a.toPath),FundamentalGroup.fromPath (projRight a.toPath))
  invFun a := FundamentalGroup.fromPath (prod a.1.toPath a.2.toPath)
  left_inv a := congrArg FundamentalGroup.fromPath (prod_projLeft_projRight a.toPath)
  right_inv a := Prod.ext (congrArg FundamentalGroup.fromPath (projLeft_prod a.1.toPath a.2.toPath))
    (congrArg FundamentalGroup.fromPath (projRight_prod a.1.toPath a.2.toPath))
  map_mul' a b := Prod.ext
    (map_mul (FundamentalGroup.map (⟨Prod.fst,continuous_fst⟩ : C(X × Y, X)) (x,y)) a b)
    (map_mul (FundamentalGroup.map (⟨Prod.snd,continuous_snd⟩ : C(X × Y, Y)) (x,y)) a b)

@[expose] def circleWinding (z : Circle) : FundamentalGroup Circle z ≃* Multiplicative ℤ :=
  let e := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm
  letI : Fact ((0:ℝ) < 1) := ⟨zero_lt_one⟩
  (loopEquiv e z).trans (AddCircle.windingNumberIso (e z))

@[expose] def torusWinding (e : X ≃ₜ Circle × Circle) (x : X) :
    FundamentalGroup X x ≃* Multiplicative ℤ × Multiplicative ℤ :=
  (loopEquiv e x).trans ((loopProd (e x).1 (e x).2).trans
    ((circleWinding (e x).1).prodCongr (circleWinding (e x).2)))

theorem torus_loops_commute (e : X ≃ₜ Circle × Circle) (x : X)
    (γ δ : Path.Homotopic.Quotient x x) : γ.trans δ = δ.trans γ := by
  let f := torusWinding e x
  apply (paths x).symm.injective
  change (FundamentalGroup.fromPath δ) * (FundamentalGroup.fromPath γ) =
    (FundamentalGroup.fromPath γ) * (FundamentalGroup.fromPath δ)
  apply f.injective
  rw [map_mul,map_mul,mul_comm]

theorem torus_loops_infinite (e : X ≃ₜ Circle × Circle) (x : X) :
    Infinite (Path.Homotopic.Quotient x x) := by
  apply (paths x).infinite_iff.mp
  exact (torusWinding e x).toEquiv.infinite_iff.mpr inferInstance

end KAWA.Uni
