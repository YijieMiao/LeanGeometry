module

public import LeanWorkspace.KAWA.ChernSymmetry
public import LeanWorkspace.KAWA.LoweredCurvature

/-!
# Kähler metrics on their geometric domains in KAWA §§2.2 and 3.2

The local arguments are points of the open chart image. Differentiation
uses the chart of that open submanifold. Every extension agreeing on the
chart gives the same derivatives there, including the computational
representatives used by the ambient matrix calculus.
-/

public section
namespace KAWA

open Matrix Complex Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology ComplexOrder

local notation "V(" m ")" => (Fin m → ℂ)
local notation "Mat(" m ")" => Matrix (Fin m) (Fin m) ℂ

/-- A Kähler metric on the given compact complex manifold. -/
abbrev KahlerMetric (n : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X] :=
  {w : ↥(closedForms n X) // IsKahler w}

namespace KahlerMetric

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]

section Local

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]

/-- Holomorphic differential of a function defined only on the open chart image. -/
@[expose] noncomputable def partialZ (e : Chart n X) (f : e.val.target → F)
    (z : e.val.target) (v : V(n)) : F :=
  let U : TopologicalSpace.Opens V(n) := ⟨e.val.target, e.val.open_target⟩
  wirtinger (f ∘ (chartAt V(n) (show U from z)).symm) z.val v

/-- Antiholomorphic differential on the same open set. -/
@[expose] noncomputable def partialBar (e : Chart n X) (f : e.val.target → F)
    (z : e.val.target) (v : V(n)) : F :=
  let U : TopologicalSpace.Opens V(n) := ⟨e.val.target, e.val.open_target⟩
  wirtingerBar (f ∘ (chartAt V(n) (show U from z)).symm) z.val v

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] in
private theorem target_germ (e : Chart n X) {f : e.val.target → F} {g : V(n) → F}
    (h : ∀ y, f y = g y.val) (z : e.val.target) :
    let U : TopologicalSpace.Opens V(n) := ⟨e.val.target, e.val.open_target⟩
    f ∘ (chartAt V(n) (show U from z)).symm =ᶠ[𝓝 z.val] g := by
  intro U
  rw [show f = g ∘ Subtype.val from funext h]
  exact ((U.chartAt_subtype_val_symm_eventuallyEq (H := V(n)) (x := z)).symm.fun_comp g)

/-- Any extension gives the same holomorphic derivative at every chart point. -/
theorem partialZ_eq (e : Chart n X) {f : e.val.target → F} {g : V(n) → F}
    (h : ∀ y, f y = g y.val) (z : e.val.target) (v : V(n)) :
    partialZ e f z v = wirtinger g z.val v := by
  exact congrArg (fun L : V(n) →L[ℝ] F ↦ (2 : ℂ)⁻¹ • (L v - I • L (I • v)))
    ((target_germ e h z).fderiv_eq (𝕜 := ℝ))

/-- Any extension gives the same antiholomorphic derivative at every chart point. -/
theorem partialBar_eq (e : Chart n X) {f : e.val.target → F} {g : V(n) → F}
    (h : ∀ y, f y = g y.val) (z : e.val.target) (v : V(n)) :
    partialBar e f z v = wirtingerBar g z.val v :=
  KAWA.wirtingerBar_congr (target_germ e h z) v

end Local

variable [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  (g : KahlerMetric n X)

/-- The row index is antiholomorphic and the column index is holomorphic. -/
@[expose] noncomputable def matrix (e : Chart n X) (z : e.val.target) : Mat(n) :=
  metricMatrix g.val e z.val

theorem matrix_posDef (e : Chart n X) (z : e.val.target) : (g.matrix e z).PosDef :=
  metricMatrix_posDef g.property e z.property

/-- The real logarithm is evaluated at a strictly positive determinant. -/
@[expose] noncomputable def logDet (e : Chart n X) (z : e.val.target) : ℝ :=
  Real.log (g.matrix e z).det.re

theorem exp_logDet (e : Chart n X) (z : e.val.target) :
    (Real.exp (g.logDet e z) : ℂ) = (g.matrix e z).det := by
  unfold logDet matrix
  rw [Real.exp_log (metricMatrix_det_pos g.property e z.property)]
  exact metricMatrix_det_real g.property e z.property

/-- The global logarithm of the volume ratio in equation (3.5). -/
@[expose] noncomputable def kahlerLog (Ω : PositiveVolume n X) :
    C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯ :=
  volumeLogRatio (kahlerVolume g.val g.property) Ω

theorem kahlerLog_eq (Ω : PositiveVolume n X) :
    ⇑(g.kahlerLog Ω) = KAWA.kahlerLog g.val Ω :=
  (KAWA.kahlerLog_eq g.property Ω).symm

theorem kahlerLog_chart (Ω : PositiveVolume n X) (e : Chart n X) (z : e.val.target) :
    g.kahlerLog Ω (e.val.symm z.val) =
      Real.log ((n.factorial : ℝ) * (g.matrix e z).det.re / Ω.density e z.val) := by
  rw [g.kahlerLog_eq]
  exact KAWA.kahlerLog_chart g.property Ω e z.property

/-- The endomorphism with entry (k,j) equal to Γᵏᵢⱼ. -/
@[expose] noncomputable def chernSymbol (e : Chart n X) (z : e.val.target)
    (i : Fin n) : Mat(n) :=
  (g.matrix e z)⁻¹ * partialZ e (g.matrix e) z (Pi.single i 1)

/-- The curvature with its last two coordinate directions fixed. -/
@[expose] noncomputable def chernCurvature (e : Chart n X) (z : e.val.target)
    (k l : Fin n) : Mat(n) :=
  -partialBar e (fun y ↦ g.chernSymbol e y k) z (Pi.single l 1)

/-- Lowering the first upper index with the metric. -/
@[expose] noncomputable def loweredCurvature (e : Chart n X) (z : e.val.target)
    (k l : Fin n) : Mat(n) :=
  g.matrix e z * g.chernCurvature e z k l

/-- Ricci tensor by contraction of the lowered curvature. -/
@[expose] noncomputable def ricciTensor (e : Chart n X) (z : e.val.target) : Mat(n) :=
  Matrix.of fun j i ↦ ((g.matrix e z)⁻¹ * g.loweredCurvature e z i j).trace

theorem chernSymbol_eq (e : Chart n X) (z : e.val.target) (i : Fin n) :
    g.chernSymbol e z i = KAWA.chernSymbol g.val e z.val i := by
  rw [chernSymbol, partialZ_eq e (f := g.matrix e) (g := metricMatrix g.val e) (fun _ ↦ rfl)]
  rfl

theorem chernCurvature_eq (e : Chart n X) (z : e.val.target) (k l : Fin n) :
    g.chernCurvature e z k l = KAWA.chernCurvature g.val e z.val k l := by
  rw [chernCurvature, partialBar_eq e (g := fun y ↦ KAWA.chernSymbol g.val e y k)
    (fun y ↦ g.chernSymbol_eq e y k)]
  rfl

theorem loweredCurvature_eq (e : Chart n X) (z : e.val.target) (k l : Fin n) :
    g.loweredCurvature e z k l = KAWA.loweredCurvature g.val e z.val k l := by
  rw [loweredCurvature, g.chernCurvature_eq]
  rfl

theorem ricciTensor_eq (e : Chart n X) (z : e.val.target) :
    g.ricciTensor e z = KAWA.ricciTensor g.val e z.val := by
  refine Matrix.ext fun j i ↦ ?_
  rw [ricciTensor, Matrix.of_apply, g.loweredCurvature_eq]
  rfl

theorem chernSymbol_coordinates (e : Chart n X) (z : e.val.target) (i j k : Fin n) :
    g.chernSymbol e z i k j = ∑ l, (g.matrix e z)⁻¹ k l *
      partialZ e (fun y ↦ g.matrix e y l j) z (Pi.single i 1) := by
  rw [g.chernSymbol_eq, KAWA.chernSymbol_coordinates g.val e z.property]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [partialZ_eq e (f := fun y ↦ g.matrix e y l j) (g := fun y ↦ metricMatrix g.val e y l j) (fun _ ↦ rfl)]
  rfl

theorem chernSymbol_symm (e : Chart n X) (z : e.val.target) (i j k : Fin n) :
    g.chernSymbol e z i k j = g.chernSymbol e z j k i := by
  rw [g.chernSymbol_eq, g.chernSymbol_eq]
  exact KAWA.chernSymbol_symm g.property e z.property i j k

theorem chernCurvature_coordinates (e : Chart n X) (z : e.val.target) (i j k l : Fin n) :
    g.chernCurvature e z k l j i =
      -partialBar e (fun y ↦ g.chernSymbol e y k j i) z (Pi.single l 1) := by
  rw [g.chernCurvature_eq, KAWA.chernCurvature_coordinates g.property e z.property]
  rw [partialBar_eq e (g := fun y ↦ KAWA.chernSymbol g.val e y k j i)
    (fun y ↦ congrArg (fun A : Mat(n) ↦ A j i) (g.chernSymbol_eq e y k))]

theorem loweredCurvature_coordinates (e : Chart n X) (z : e.val.target) (i j k l : Fin n) :
    g.loweredCurvature e z k l j i =
      ∑ p, g.matrix e z j p * g.chernCurvature e z k l p i :=
  Matrix.mul_apply

theorem ricciTensor_contraction (e : Chart n X) (z : e.val.target) (i j : Fin n) :
    g.ricciTensor e z j i =
      ∑ k, ∑ l, (g.matrix e z)⁻¹ k l * g.loweredCurvature e z i j l k := by
  simp only [ricciTensor, Matrix.of_apply, Matrix.trace, diag_apply, Matrix.mul_apply]

/-- Equation (2.2) with both derivatives defined on the open chart image. -/
theorem ricciTensor_log_det (e : Chart n X) (z : e.val.target) (i j : Fin n) :
    g.ricciTensor e z j i = -partialZ e
      (fun y ↦ partialBar e (fun p ↦ (g.logDet e p : ℂ)) y (Pi.single j 1))
        z (Pi.single i 1) := by
  let L (p : V(n)) := (Real.log (metricMatrix g.val e p).det.re : ℂ)
  rw [g.ricciTensor_eq, KAWA.ricciTensor_log_det g.property e z.property]
  rw [partialZ_eq e (g := fun y ↦ wirtingerBar L y (Pi.single j 1))
    (fun y ↦ partialBar_eq e (f := fun p ↦ (g.logDet e p : ℂ)) (g := L) (fun _ ↦ rfl) y (Pi.single j 1))]

theorem ricciForm_matrix (e : Chart n X) (z : e.val.target) :
    metricMatrix (ricciForm g.val g.property) e z.val = g.ricciTensor e z := by
  rw [g.ricciTensor_eq]
  exact KAWA.ricciForm_matrix g.property e z.property

/-- The mixed second derivative and the quadratic correction in §2.2. -/
theorem loweredCurvature_formula (e : Chart n X) (z : e.val.target) (i j k l : Fin n) :
    g.loweredCurvature e z k l j i =
      -partialZ e (fun y ↦ partialBar e (fun p ↦ g.matrix e p j i) y (Pi.single l 1))
        z (Pi.single k 1) +
      ∑ p, ∑ q, (g.matrix e z)⁻¹ p q *
        partialZ e (fun y ↦ g.matrix e y q i) z (Pi.single k 1) *
        partialBar e (fun y ↦ g.matrix e y j p) z (Pi.single l 1) := by
  have hb (r : Fin n) (y : e.val.target) :
      partialBar e (fun p ↦ g.matrix e p j r) y (Pi.single l 1) =
        wirtingerBar (fun p ↦ metricMatrix g.val e p j r) y.val (Pi.single l 1) :=
    partialBar_eq e (f := fun p ↦ g.matrix e p j r) (g := fun p ↦ metricMatrix g.val e p j r)
      (fun _ ↦ rfl) y (Pi.single l 1)
  rw [g.loweredCurvature_eq, KAWA.loweredCurvature_formula g.property e z.property,
    partialZ_eq e (g := fun y ↦ wirtingerBar (fun p ↦ metricMatrix g.val e p j i)
      y (Pi.single l 1)) (hb i)]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hb p, partialZ_eq e (f := fun y ↦ g.matrix e y q i)
    (g := fun y ↦ metricMatrix g.val e y q i) (fun _ ↦ rfl)]
  rfl

theorem scalarCurvature_coordinates (e : Chart n X) (z : e.val.target) :
    (scalarCurvature g.val g.property (e.val.symm z.val) : ℂ) =
      ∑ i, ∑ j, (g.matrix e z)⁻¹ i j * g.ricciTensor e z j i := by
  rw [g.ricciTensor_eq]
  exact KAWA.scalarCurvature_coordinates g.property e z.property

end KahlerMetric
end KAWA
