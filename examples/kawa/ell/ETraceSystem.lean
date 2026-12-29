module

public import EBlock
public import EGradientBlock
public import ECoordinateBlock

/-! # Regularity with the coordinate row and trace linearization -/

public section
noncomputable section
namespace KAWA.Elliptic
open Set Filter MeasureTheory DifferentialGeometry.Analysis.Schauder
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 5

variable {n l : ℕ} {α ε lam : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "W" => EuclideanSpace ℝ (Fin l)
local notation "P" => (E →L[ℝ] W)
variable {U : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
  {Ψ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin l)) → ℝ}

/-- A symmetric derivative block and a single coordinate row suffice for
local smoothness. The scalar equation is only linearized at zero. -/
theorem smooth_of_trace_constraint (hn : 1 ≤ n) (ha : 0 < α) (hb : α < 1)
    (ho : IsOpen U) (hu : isLocallyHolderCkAlpha 1 α u U)
    {x : E} (hx : x ∈ U) (hz : fderiv ℝ u x = 0)
    {F : P → ℝ} (hF : ContDiff ℝ ∞ F) (he : ∀ y ∈ U, F (fderiv ℝ u y) = 0)
    {ι : Type} [Fintype ι] (a : ι → E) (L : ι → W →L[ℝ] ℝ) (T : W →L[ℝ] ℝ)
    (sep : ∀ A : P, (∀ i j, L i (A (a j)) = 0) → (∀ i, T (A (a i)) = 0) → A = 0)
    (hs : ∀ y ∈ U, ∀ i j, L i (fderiv ℝ u y (a j)) = L j (fderiv ℝ u y (a i)))
    (ht : ∀ y ∈ U, ∀ v, T (fderiv ℝ u y v) = ⟪y-x,v⟫_ℝ)
    (b : E) (hf : ∀ A : P, fderiv ℝ F 0 A = (∑ i, L i (A (a i))) + T (A b)) :
    ∃ V ∈ 𝓝 x, IsOpen V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ u V := by
  have hd : ContDiffOn ℝ 1 u U := by simpa using hu.1
  obtain ⟨B,hB,hbb,hw⟩ := gradient_block ho hd a L hs
  let a' : Option ι → E := fun i ↦ Option.elim i b a
  obtain ⟨D,g,hD,hdd,hdw⟩ := coordinate_block ho hd a' T x ht
  refine smooth_of_constraint hn ha hb ho hu hx hz hF he ((1/2:ℝ) • B + D) ?_ ?_ g
    (add_weak_corrections ho hd B D g hw hdw)
  · intro A C
    simp only [add_apply,smul_apply,hB A C,hD A C]
  intro A hA
  simp only [hf A,add_apply,smul_apply,smul_eq_mul,hbb,hdd,Fintype.sum_option]
  exact block_positive a L T sep b A hA

end KAWA.Elliptic
