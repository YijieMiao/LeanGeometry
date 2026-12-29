module

public import YControl
public import YMean

/-! # Solution-independent C⁰ and metric bounds along the Calabi continuity path -/

public section
noncomputable section
namespace KAWA.Yau
open KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

/-- The potential may be shifted by an arbitrary constant. The estimate
is independent of that choice, of the scale factor k and of the solution. -/
theorem path_oscillation [NeZero n] [ConnectedSpace X] (hp : IsKahler p) (F : FunR) :
    ∃ O : ℝ, ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 0 < k → ∀ (u : FunR) (q : ↥(closedForms n X)),
        IsKahler q → q = p + ddC n X u →
        (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
        ∀ x y, u x - u y ≤ O := by
  obtain ⟨A,D,hA,_,ht⟩ := exponential_control hp F
  obtain ⟨c,hc,hw⟩ := maximum_mass hp D
  obtain ⟨L,hl⟩ := potential_l1 hp
  refine ⟨(L + μ(hp).real univ * (1/A)) / c, ?_⟩
  intro s hs k hk u q hq hu he
  obtain ⟨w,m,hm,he',hn,hx,hd⟩ := ht s hs k hk u q hq hu he
  obtain ⟨v,b,hv,hdd,hv0,hy⟩ := normalize_max u
  have hvk : IsKahler (p + ddC n X v) := by rw [hdd, ← hu]; exact hq
  have hmax (x : X) : u x ≤ b := sub_nonpos.mp ((hv x) ▸ hv0 x : u x - b ≤ 0)
  have hmb : m ≤ b := (hm (Classical.arbitrary X)).trans (hmax _)
  have h := osc_of_exp_mass hp v w hA hc hmb (fun x ↦ by rw [hv, sub_add_cancel]; exact hm x)
    (fun x ↦ by rw [hv, sub_add_cancel]; exact he' x)
    (hl v hvk hv0 hy) (hw w hn hx hd)
  exact fun x y ↦ (sub_le_sub (hmax x) (hm y)).trans h

/-- Uniform two-sided bounds on every chart, in all positive dimensions. -/
theorem path_equivalence [NeZero n] [ConnectedSpace X] (hp : IsKahler p) (F : FunR) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 0 < k → ∀ (u : FunR) (q : ↥(closedForms n X)),
        ∀ hq : IsKahler q, q = p + ddC n X u →
        (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
        (∀ x, metricTrace hp q x ≤ C ∧ metricTrace hq p x ≤ C) ∧
        ∀ (e : Chart n X) (z : V), z ∈ e.val.target → ∀ v : V,
          q.val e z ![v,Complex.I • v] ≤ C * p.val e z ![v,Complex.I • v] ∧
          p.val e z ![v,Complex.I • v] ≤ C * q.val e z ![v,Complex.I • v] := by
  obtain ⟨O,ho⟩ := path_oscillation hp F
  obtain ⟨C,hC,h⟩ := equivalent_of_osc hp F O
  exact ⟨C,hC,fun s hs k hk u q hq hu he ↦
    h s hs k hk u q hq hu he (ho s hs k hk u q hq hu he)⟩

end KAWA.Yau
