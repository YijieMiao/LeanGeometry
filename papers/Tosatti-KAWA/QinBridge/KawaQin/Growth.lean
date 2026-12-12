module

public import KawaQin.Intersections
public import KawaQin.CalabiYau
public import LeanWorkspace.KAWA.PositivePolynomial

/-! # Growth of the actual volume in KAWA §6.2

The largest nonzero mixed intersection gives the power of time, without
assuming abundance. Identifying it with Kodaira dimension is a separate step.
-/

public section
namespace KAWA
open Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology
attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ a b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)
local notation "V" => Fin n → ℂ

/-- Coefficients, including constant and leading terms, with the top-power
normalization. We use fixed interpolation nodes before integrating. -/
theorem coeff_topPower_polynomial (h₀ : IsKahler w₀) (a : ↥(closedForms n X))
    {p : Polynomial ℝ} (hd : p.degree < ↑(n+1))
    (he : ∀ t : ℝ, p.eval t = topPowerIntegral h₀ (w₀ + t • a)) (S : Finset (Fin n)) :
    p.coeff S.card = (n.choose S.card : ℝ) * mixedPowerIntegral h₀ a S := by
  let : IsFiniteMeasure μ(h₀) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let D := Finset.range (n+1)
  let v : ℕ → ℝ := fun i ↦ i
  let B := fun i ↦ (Lagrange.basis D v i).coeff S.card
  let f := fun i ↦ relativeDet h₀ (w₀ + v i • a)
  have hi (i : ℕ) : Integrable (fun x ↦ (n.factorial : ℝ) * f i x * B i) μ(h₀) :=
    (((continuous_relativeDet h₀ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _).mul_const _
  have hle : S.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
  have hc : (n.choose S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hle) : 0 < (_ : ℝ)).ne'
  have hform (x : X) := mixedDetRatio_interpolation h₀ a S (achart V x)
    (show x ∈ (achart V x).val.source from mem_chart_source _ _)
  have h := congrArg (fun q : Polynomial ℝ ↦ q.coeff S.card)
    (Lagrange.eq_interpolate (show Set.InjOn v ↑D from Nat.cast_injective.injOn)
      (f := p) (by unfold D; rwa [Finset.card_range]))
  have hMI : mixedPowerIntegral h₀ a S =
      ∫ x, (∑ i ∈ D, (n.factorial : ℝ) * f i x * B i) / (n.choose S.card : ℝ) ∂μ(h₀) :=
    integral_congr_ae (Eventually.of_forall hform)
  rw [hMI]
  rw [integral_div, mul_div_cancel₀ _ hc, integral_finsetSum D
    (f := fun i x ↦ (n.factorial : ℝ) * f i x * B i) (fun i _ ↦ hi i)]
  simp only [integral_mul_const, integral_const_mul]
  simpa only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    he, topPowerIntegral, B, f] using h

/-- The mixed integral depends only on the cohomology class of the inserted form. -/
theorem mixedPowerIntegral_eq_of_class_eq (h₀ : IsKahler w₀)
    (ha : classOf n X a = classOf n X b) (S : Finset (Fin n)) :
    mixedPowerIntegral h₀ a S = mixedPowerIntegral h₀ b S := by
  obtain ⟨p,hd,he⟩ := topPowerIntegral_polynomial h₀ w₀ a
  have hb (t : ℝ) : p.eval t = topPowerIntegral h₀ (w₀ + t • b) := by
    rw [he]
    exact topPowerIntegral_eq_of_class_eq h₀ (by rw [map_add, map_smul, ha, map_add, map_smul])
  have hle : S.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
  apply mul_left_cancel₀ (Nat.cast_pos.mpr (Nat.choose_pos hle) : 0 < (n.choose S.card : ℝ)).ne'
  rw [← coeff_topPower_polynomial h₀ a hd he, ← coeff_topPower_polynomial h₀ b hd hb]

namespace IsKahlerRicciFlowOn

/-- The second mixed intersection on p. 79 with the canonical class
itself, for every bounded-volume immortal flow in complex dimension ≥ 2. -/
theorem canonical_second_mixed_zero (hw : IsKahlerRicciFlowOn w₀ w ⊤)
    (hn : 2 ≤ n) (h₀ : IsKahler w₀) (ha : classOf n X a = -firstChernClass w₀ h₀)
    {C : ℝ} (hC : ∀ (s : ℝ) (hs : 0 ≤ s), kahlerMetricVolume
      (hw.kahler_at_time hs ENNReal.ofReal_lt_top) ≤ C) :
    (∃ S : Finset (Fin n), S.card = 2 ∧ mixedPowerIntegral h₀ a S = 0) ∧
      firstChernClass w₀ h₀ = 0 := by
  have hn' : 0 < n := by omega
  have hnef : IsNef n X (classOf n X a) := ha.symm ▸ hw.nef_of_immortal h₀
  obtain ⟨hm,hz⟩ := nef_mixed_vanishing hn' h₀ hnef
    (hw.firstMixed_zero_of_bounded_volume hn' h₀ ha hC)
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (show 2 ≤ _ by simpa using hn)
  exact ⟨⟨S,hS,hm S (Finset.card_pos.mp (by omega))⟩,neg_eq_zero.mp (ha.symm.trans hz)⟩

/-- On a nonempty compact manifold the power d is the largest number of
slope factors giving a nonzero mixed intersection. The leading coefficient
and a single comparison constant are valid for the original time variable. -/
theorem topPower_growth [Nonempty X] (hw : IsKahlerRicciFlowOn w₀ w ⊤)
    (h₀ : IsKahler w₀) (ha : classOf n X a = -((2 * Real.pi) • firstChernClass w₀ h₀)) :
    ∃ S : Finset (Fin n), 0 < mixedPowerIntegral h₀ a S ∧
      (∀ T : Finset (Fin n), S.card < T.card → mixedPowerIntegral h₀ a T = 0) ∧
      Tendsto (fun t : ℝ ↦ topPowerIntegral h₀ (w t) / t ^ S.card) atTop
        (𝓝 ((n.choose S.card : ℝ) * mixedPowerIntegral h₀ a S)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
        C⁻¹ * (t + 1)^S.card ≤ topPowerIntegral h₀ (w t) ∧
        topPowerIntegral h₀ (w t) ≤ C * (t + 1)^S.card := by
  obtain ⟨p,hd,he⟩ := topPowerIntegral_polynomial h₀ w₀ a
  have he' (t : ℝ) (ht : 0 ≤ t) : topPowerIntegral h₀ (w t) = p.eval t := by
    rw [he]
    exact topPowerIntegral_eq_of_class_eq h₀ (hw.class_eq_ray h₀ ha ht ENNReal.ofReal_lt_top)
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 < p.eval t := by
    rw [← he' t ht]
    exact topPowerIntegral_pos_of_mem h₀ ⟨_, hw.kahler_at_time ht ENNReal.ofReal_lt_top, rfl⟩
  have hne : p ≠ 0 := fun hz ↦ by simpa [hz] using hp 0 le_rfl
  have hle := Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hne).mpr hd)
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (show p.natDegree ≤ _ by simpa using hle)
  obtain ⟨hl,C,hC,hb⟩ := VolumeGrowth.positive_polynomial_bounds p hp
  have hcoeff := coeff_topPower_polynomial h₀ a hd he S
  have hlead : p.leadingCoeff = (n.choose S.card : ℝ) * mixedPowerIntegral h₀ a S := by
    rw [← hcoeff, hS]; rfl
  refine ⟨S,?_,?_,?_,C,hC,?_⟩
  · rw [hlead] at hl
    exact pos_of_mul_pos_right hl (Nat.cast_nonneg _)
  · intro T hT
    have hle' : T.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ T
    rw [hS] at hT
    have hz := Polynomial.coeff_eq_zero_of_natDegree_lt hT
    rw [coeff_topPower_polynomial h₀ a hd he T] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_pos.mpr (Nat.choose_pos hle') : 0 < (_ : ℝ)).ne'
  · rw [← hlead, hS]
    apply (VolumeGrowth.ratio_tendsto_leading p hne 0).congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [add_zero, he' t ht]
  · intro t ht
    rw [hS, he' t ht]
    exact hb t ht

end IsKahlerRicciFlowOn
end KAWA
