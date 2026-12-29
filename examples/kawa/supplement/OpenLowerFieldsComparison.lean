module

public import OpenLowerFields
import all OpenMetricClock
import all MetricClock

/-!
# Lower-order metric fields from local two-sided comparison

Tosatti, KAWA lecture notes v5, Theorem 3.11, p. 23. Use the local
first-derivative estimate, the parabolic modulus for the metric and the
compact family of principal matrices. Common bounds are selected before
the lifespan and before taking restrictions or translating the clock.
-/

public section
noncomputable section
namespace KAWA.OpenDomain
open Matrix Complex Set KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => Matrix ι ι ℝ

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

private theorem spatial_bound (e : Chart n X) (L : EU ≃L[ℝ] V) (D : ℝ) :
    ∃ H : ℝ≥0, ∀ (w : ↥(closedForms n X)) (y : EU), L y ∈ e.val.target →
      ‖iteratedFDeriv ℝ 1 (w.val e) (L y)‖ ≤ D →
      ‖(show SourceLinearMap EU Mat from fderiv ℝ (metricMatrix w e ∘ L) y)‖ ≤ H := by
  let B := ‖formMatrixMap (n := n)‖₊ * D.toNNReal
  refine ⟨B * ‖L.toContinuousLinearMap‖₊,?_⟩
  intro w y hy hd
  have hb : ‖(show SourceLinearMap V Mat from fderiv ℝ (metricMatrix w e) (L y))‖ ≤ B :=
    (form_derivative_le w e hy).trans (mul_le_mul_of_nonneg_left
      (hd.trans (Real.le_coe_toNNReal D)) (norm_nonneg _))
  have he := ((metricMatrix_smooth w e hy).differentiableAt (by simp)).hasFDerivAt.comp y
    L.toContinuousLinearMap.hasFDerivAt
  rw [he.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

private theorem collect_bounds (L : EU ≃L[ℝ] V) {K : Set M} (hk : IsCompact K)
    (A B C D : ℝ≥0) :
    ∃ H : ℝ≥0, ∀ (S : Set (ParabolicPoint EU)) (G : ℝ → EU → Mat),
      (∀ p ∈ S, (G p.time p.space).PosDef ∧
        ‖G p.time p.space‖ ≤ A ∧ ‖(G p.time p.space)⁻¹‖ ≤ A) →
      (∀ p ∈ S, ‖(show SourceLinearMap EU Mat from fderiv ℝ (G p.time) p.space)‖ ≤ B) →
      LipschitzOnWith C (fun p ↦ G p.time p.space) S →
      MapsTo (fun p ↦ complexHeatMatrix L (G p.time p.space)) S K →
      LipschitzOnWith D (fun p ↦ (G p.time p.space)⁻¹) S →
      LipschitzOnWith D (fun p ↦ complexHeatMatrix L (G p.time p.space)) S →
      LowerFields L K H S G := by
  obtain ⟨J,hJ⟩ := hk.exists_bound_of_continuousOn continuousOn_id
  let H := max (max A B) (max C (max D J.toNNReal))
  have h₁ : A ≤ H := le_max_of_le_left (le_max_left _ _)
  have h₂ : B ≤ H := le_max_of_le_left (le_max_right _ _)
  have h₃ : C ≤ H := le_max_of_le_right (le_max_left _ _)
  have h₄ : D ≤ H := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have h₅ : J.toNNReal ≤ H := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  refine ⟨H,?_⟩
  intro S G hg hd hl hm hi ha
  exact ⟨fun p hp ↦ (hg p hp).1,
    fun p hp ↦ (hg p hp).2.1.trans (NNReal.coe_le_coe.mpr h₁),
    fun p hp ↦ (hd p hp).trans (NNReal.coe_le_coe.mpr h₂),hl.weaken h₃,
    fun p hp ↦ (hg p hp).2.2.trans (NNReal.coe_le_coe.mpr h₁),hi.weaken h₄,
    fun _ hp ↦ hm hp,
    fun _ hp ↦ (hJ _ (hm hp)).trans ((Real.le_coe_toNNReal J).trans (NNReal.coe_le_coe.mpr h₅)),
    ha.weaken h₄⟩

variable [DecidableEq ι] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
    [SigmaCompactSpace X] {b : ↥(closedForms n X)}

/-- A single compact positive family and a single lower-order bound
on every translated closed cylinder contained in the smaller ball.
A positive delay removes all dependence on the initial metric. Neither
bound uses a finite terminal time or the size of the translated cylinder. -/
theorem lower_fields_of_comparison (hb : IsKahler b)
    {U : Set X} (hu : IsOpen U) (e : Chart n X) (L : EU ≃L[ℝ] V) (o : EU)
    {r R : ℝ} (hr : r < R) (hs : MapsTo L (Metric.closedBall o R) e.val.target)
    (hin : ∀ y ∈ Metric.closedBall o R, e.val.symm (L y) ∈ U)
    {N : ℝ} (hN : 0 < N) :
    ∃ K : Set M, IsCompact K ∧ (∀ A ∈ K, A.PosDef) ∧
      ∃ B : ℝ → ℝ≥0, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ B₀ : ℝ≥0,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ (x : EU) (R' T : ℝ≥0) (s : ℝ),
        Metric.closedBall x (R' : ℝ) ⊆ Metric.closedBall o r →
        0 ≤ s → ENNReal.ofReal (s+T) < τ →
        let G := fun t y ↦ metricMatrix (w (s+t)) e (L y)
        LowerFields L K B₀ (cylinder x R' T) G ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ s → LowerFields L K (B ε) (cylinder x R' T) G := by
  let W := L '' Metric.closedBall o R
  have hk : IsCompact W := (isCompact_closedBall o R).image L.continuous
  have hi : ∀ z ∈ W, e.val.symm z ∈ U := by rintro _ ⟨y,hy,rfl⟩; exact hin y hy
  obtain ⟨A,_,hA⟩ := exists_metric_inverse_bound hb e hk hs.image_subset hN
  obtain ⟨D,hD⟩ := chart_derivative_bound_of_comparison hb hu e hk hs.image_subset hi hN
  obtain ⟨C,hC⟩ := metricMatrix_parabolic_of_comparison hb hu e L o hr hs hin hN
  obtain ⟨K,hK,hpos,F,hF⟩ := principal_parabolic_of_comparison hb hu e L o hr hs hin hN
  choose J hJ using spatial_bound e L
  choose H hH using collect_bounds L hK A.toNNReal
  refine ⟨K,hK,hpos,fun ε ↦ H (J (D ε)) (C ε) (F ε),?_⟩
  intro w₀ hw₀
  obtain ⟨D₀,hD₀⟩ := hD w₀ hw₀
  obtain ⟨C₀,hC₀⟩ := hC w₀ hw₀
  obtain ⟨F₀,hF₀⟩ := hF w₀ hw₀
  refine ⟨H (J D₀) C₀ F₀,?_⟩
  intro τ w hw hc
  let G := fun t ↦ metricMatrix (w t) e ∘ L
  let Q := fun ε : ℝ ↦ parabolicCylinder {t : ℝ | ε ≤ t ∧ ENNReal.ofReal t < τ}
    (Metric.closedBall o r)
  have hd := hD₀ τ w hw hc
  have hg := hC₀ τ w hw hc
  have ha := hF₀ τ w hw hc
  have hm (p : ParabolicPoint EU) (hp : p ∈ Q 0) :
      (G p.time p.space).PosDef ∧ ‖G p.time p.space‖ ≤ A.toNNReal ∧
      ‖(G p.time p.space)⁻¹‖ ≤ A.toNNReal := by
    have hy := Metric.closedBall_subset_closedBall hr.le hp.2
    have ht := flow_slice hw hp.1.1 hp.1.2
    have h := hA (w p.time) ht _ (mem_image_of_mem _ hy)
      (hc _ hp.1.1 hp.1.2 e _ (hs hy) (hin _ hy))
    exact ⟨metricMatrix_posDef ht e (hs hy),h.1.trans (Real.le_coe_toNNReal A),
      h.2.trans (Real.le_coe_toNNReal A)⟩
  have h₀ : LowerFields L K (H (J D₀) C₀ F₀) (Q 0) G := by
    refine hH _ _ _ (Q 0) G hm ?_ hg.1 ha.1 ha.2.1.1 ha.2.1.2
    intro p hp
    have hy := Metric.closedBall_subset_closedBall hr.le hp.2
    exact hJ D₀ (w p.time) _ (hs hy) (hd _ hp.1.1 hp.1.2 _ (mem_image_of_mem _ hy)).1
  intro x R' T s hx hs₀ ht
  refine ⟨h₀.on_shifted_cylinder hx hs₀ ht,?_⟩
  intro ε hε hεs
  have hsub : Q ε ⊆ Q 0 := fun _ hp ↦ ⟨⟨hε.le.trans hp.1.1,hp.1.2⟩,hp.2⟩
  have h₁ : LowerFields L K (H (J (D ε)) (C ε) (F ε)) (Q ε) G := by
    refine hH _ _ _ (Q ε) G (fun p hp ↦ hm p (hsub hp)) ?_ (hg.2 ε hε)
      (ha.1.mono_left hsub) (ha.2.2 ε hε).1 (ha.2.2 ε hε).2
    intro p hp
    have hy := Metric.closedBall_subset_closedBall hr.le hp.2
    exact hJ (D ε) (w p.time) _ (hs hy)
      ((hd _ (hε.le.trans hp.1.1) hp.1.2 _ (mem_image_of_mem _ hy)).2 ε hε hp.1.1)
  exact h₁.on_shifted_cylinder hx hεs ht

end KAWA.OpenDomain
