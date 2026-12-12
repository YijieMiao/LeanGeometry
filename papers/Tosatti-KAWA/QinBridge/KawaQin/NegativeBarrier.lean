module

public import KawaQin.GeneralMass

/-!
# Zero barrier in the negative-class case of KAWA §5

The background and the volume are chosen before every initial metric.
The comparison constant may depend on that metric, but not on the flow,
the time window, a chart, or a point.
-/

public section
namespace KAWA
open Set Filter MeasureTheory
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology ComplexOrder MatrixOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ χ : ↥(closedForms n X)}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- The constant zero function supplies all barrier data on X, with no poles. -/
theorem negative_class_barrier (h₀ : IsKahler w₀)
    (hneg : -firstChernClass w₀ h₀ ∈ kahlerCone n X) :
    ∃ (χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) (ψ : X → WithBot ℝ),
      IsKahler χ ∧ classOf n X χ = -(2 * Real.pi) • firstChernClass w₀ h₀ ∧
      ricciVolume Ω = -χ ∧ ψ = (fun _ ↦ 0) ∧ UpperSemicontinuous ψ ∧
      (∀ x, ψ x ≤ 0) ∧ (Nonempty X → sSup (range ψ) = 0) ∧
      {x | ψ x = ⊥} = ∅ ∧
      (∀ x, ContinuousAt ψ x ∧
        ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x) ∧
      ∀ (a₀ : ↥(closedForms n X)) (ha₀ : IsKahler a₀),
        (∀ Θ : PositiveVolume n X,
          Integrable (fun _ : X ↦ (0 : ℝ)) (positiveVolumeMeasure ha₀ Θ) ∧
          ∀ᵐ x ∂(positiveVolumeMeasure ha₀ Θ), ψ x = ((0 : ℝ) : WithBot ℝ)) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ (e : Chart n X) z, z ∈ e.val.target →
          ε • metricMatrix a₀ e z ≤ metricMatrix χ e z +
            leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z) := by
  have hc := (kahlerCone n X).smul_mem (mul_pos zero_lt_two Real.pi_pos) hneg
  rw [smul_neg,← neg_smul] at hc
  obtain ⟨χ,hη,hclass⟩ := hc
  obtain ⟨F,_,hF⟩ := prescribed_ricci_volume h₀ χ hclass (kahlerVolume w₀ h₀)
  refine ⟨χ,scaleVolume _ F,fun _ ↦ 0,hη,hclass,hF,rfl,continuous_const.upperSemicontinuous,
    fun _ ↦ le_rfl,?_,?_,fun _ ↦ ⟨continuousAt_const,contMDiffAt_const⟩,?_⟩
  · intro hX
    rw [range_const,csSup_singleton]
  · exact eq_empty_of_forall_notMem fun _ ↦ WithBot.zero_ne_bot
  intro a₀ ha₀
  refine ⟨fun _ ↦ ⟨integrable_zero _ _ _,Eventually.of_forall fun _ ↦ rfl⟩,?_⟩
  obtain ⟨r,hr,hpos⟩ := negative_background_time hη a₀
  refine ⟨-r,neg_pos.mpr hr,?_⟩
  intro e z hz
  have h := (metricMatrix_posDef hpos e hz).posSemidef.nonneg
  rw [metricMatrix_add,metricMatrix_smul] at h
  have hzero : leviMatrix (fderiv ℝ (fderiv ℝ
      ((fun _ : X ↦ (0 : WithBot ℝ).unbotD 0) ∘ e.val.symm)) z) = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    apply Complex.ext <;> simp [leviMatrix,leviValue,Function.comp_def]
  rw [hzero,add_zero,← sub_nonneg,neg_smul,sub_neg_eq_add]
  exact h

end KAWA
