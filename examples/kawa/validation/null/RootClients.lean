import KAWANull
open KAWA KAWA.CT Set MeasureTheory
open scoped ContDiff Manifold MatrixOrder ComplexOrder
noncomputable section
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b a : ↥(closedForms n X)} {u : X → WithBot ℝ} {ε : ℝ}
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
example [PreconnectedSpace X] (hb : IsKahler b) (hm : ∀ x, LogModelAt n u x)
    {x : X} (h : u x ≠ ⊥) (he : 0 < ε) (hl : ∀ x, UpperLeviAt b a ε u x) :
    0 < ε ∧ IsAnalyticSubvariety (Fin n → ℂ) {x | u x = ⊥} ∧ UpperSemicontinuous u ∧
    (∀ Ω : PositiveVolume n X,
      Integrable (fun x ↦ (u x).unbotD 0) (positiveVolumeMeasure hb Ω) ∧
      ∀ᵐ x ∂positiveVolumeMeasure hb Ω, u x ≠ ⊥) ∧
    (∀ x, u x ≠ ⊥ → ContinuousAt u x ∧
      ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (u y).unbotD 0) x) ∧
    ∀ (e : Chart n X) z, z ∈ e.val.target → u (e.val.symm z) ≠ ⊥ →
      ε • metricMatrix b e z ≤ metricMatrix a e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (u y).unbotD 0) ∘ e.val.symm)) z) :=
  ⟨he, log_barrier_properties hb hm (weakModel_dense (fun y ↦ (hm y).weak) h) hl⟩
example [PreconnectedSpace X] (hb : IsKahler b) {A : Set X}
    (ha : IsAnalyticSubvariety (Fin n → ℂ) A) (hp : A ≠ univ) :
    ∀ᵐ x ∂DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure
      (realEuclideanModel n) X (realMetric hb), x ∉ A :=
  analytic_ae_compl hb ha (dense_compl_analytic ha hp)
variable {T : ℝ} {w : ℝ → ↥(closedForms n X)}
example (hb : IsKahler b) (hw : IsKahlerRicciFlow b w T) (ht : 0 < T)
    (hα : classOf n X a = classOf n X b - (2 * Real.pi * T) • firstChernClass b hb)
    (hm : ∀ x, LogModelAt n u x) (he : 0 < ε) (hl : ∀ x, UpperLeviAt b a ε u x)
    (U : TopologicalSpace.Opens X) [Nonempty U] (hU : ∀ x ∈ U, u x ≠ ⊥) :
    ∃ g : ↥(closedForms n U), OpenDomain.IsKahler g ∧
      ∀ (e : Chart n U) (j : ℕ) (K : Set (Fin n → ℂ)), IsCompact K → K ⊆ e.val.target →
      TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ j ((OpenDomain.restrictForm U (w t)).val e))
        (iteratedFDeriv ℝ j (g.val e)) (nhdsWithin T (Iio T)) K :=
  (flow_from_model hb hw ht hα hm he hl).2.2 U hU
end
