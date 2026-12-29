module

public import YPath

/-! # Limiting normalization from the prescribed density alone -/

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

/-- The scale factor is continuous along the path, without any compactness
or convergence assumption on the potentials. -/
theorem path_scale [Nonempty X] (hp : IsKahler p) (F : FunR)
    (s k : ℕ → ℝ) (u : ℕ → FunR) {r : ℝ}
    (hs : ∀ i, s i ∈ Icc (0:ℝ) 1) (hr : Tendsto s atTop (𝓝 r))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = k i * Real.exp (s i * F x)) :
    ∃ b : ℝ, 0 < b ∧ Tendsto k atTop (𝓝 b) ∧
      (∫ x, b * Real.exp (r * F x) ∂μ(hp)) = ∫ _ : X, (1:ℝ) ∂μ(hp) := by
  let : IsFiniteMeasure μ(hp) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  obtain ⟨C,_,hC⟩ := bounded_smooth F
  let E := fun t x ↦ Real.exp (t * F x)
  let I := fun t ↦ ∫ x, E t x ∂μ(hp)
  let M := ∫ _ : X, (1:ℝ) ∂μ(hp)
  have hc (t : ℝ) : Continuous (E t) := (continuous_const.mul F.contMDiff.continuous).rexp
  have hI (t : ℝ) : 0 < I t := mass_positive hp (hc t) fun _ ↦ Real.exp_pos _
  have hM : 0 < M := mass_positive hp continuous_const fun _ ↦ one_pos
  have ht : Tendsto (fun i ↦ I (s i)) atTop (𝓝 (I r)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Real.exp C)
      (Eventually.of_forall fun i ↦ (hc (s i)).aestronglyMeasurable)
      (Eventually.of_forall fun i ↦ Eventually.of_forall fun x ↦ ?_)
      (integrable_const _) (Eventually.of_forall fun x ↦ (hr.mul_const (F x)).rexp)
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact (le_abs_self _).trans (by rw [abs_mul,abs_of_nonneg (hs i).1]
                                    exact (mul_le_of_le_one_left (abs_nonneg _) (hs i).2).trans (hC x))
  refine ⟨M / I r,div_pos hM (hI r),?_,?_⟩
  · apply (tendsto_const_nhds.div ht (hI r).ne').congr
    intro i
    have hm := density_mass hp ((class_eq_iff n X (p + ddC n X (u i)) p).mpr ⟨u i,rfl⟩)
    simp_rw [he i, self_density,integral_const_mul] at hm
    exact ((eq_div_iff (hI (s i)).ne').mpr hm).symm
  rw [integral_const_mul]
  exact div_mul_cancel₀ _ (hI r).ne'

/-- The upper-test inequality at a smooth limit is enough. Equality follows
by conservation of total mass, even before checking positivity. -/
theorem density_of_lower (hp : IsKahler p) (f : FunR) (D : X → ℝ) (hc : Continuous D)
    (hm : (∫ x, D x ∂μ(hp)) = ∫ _ : X, (1:ℝ) ∂μ(hp))
    (hl : ∀ x, D x ≤ relativeDet hp (p + ddC n X f) x) :
    ∀ x, relativeDet hp (p + ddC n X f) x = D x := by
  let : μ(hp).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  let q := p + ddC n X f
  have hv := density_mass hp ((class_eq_iff n X q p).mpr ⟨f,rfl⟩)
  simp_rw [self_density] at hv
  have hq := continuous_relativeDet hp q
  have hi := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp) hq
  have hd := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp) hc
  intro x
  by_contra hne
  have hh : 0 < ∫ y, relativeDet hp q y - D y ∂μ(hp) :=
    integral_pos_of_integrable_nonneg_ne_zero (x := x) (hq.sub hc) (hi.sub hd)
      (fun y ↦ sub_nonneg.mpr (hl y)) (sub_ne_zero.mpr hne)
  rw [integral_sub hi hd,hv,hm,sub_self] at hh
  exact lt_irrefl _ hh

end KAWA.Yau
