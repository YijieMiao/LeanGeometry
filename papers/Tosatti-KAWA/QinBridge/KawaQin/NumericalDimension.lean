module

public import KawaQin.CanonicalGrowth
public import KawaQin.Monotonicity
public import KawaQin.Big

/-!
# Numerical dimension of a nef class and the growth exponent in KAWA §6.2

We use the mixed-intersection definition of numerical dimension. Independence
of both the representative and the background is proved below. This does not
identify the numerical dimension with the Kodaira dimension.
-/

public section
namespace KAWA
open Matrix MeasureTheory
open scoped Manifold ContDiff
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w v a : ↥(closedForms n X)}

/-- The intersection definition, used for nef classes only. -/
@[expose] noncomputable def nefNumericalDimension (hw : IsKahler w) (c : H11 n X) : ℕ :=
  (Finset.univ.filter (fun S : Finset (Fin n) ↦
    mixedPowerIntegral hw (h11_exists_representative c).choose S ≠ 0)).sup Finset.card

theorem nefNumericalDimension_eq (hw : IsKahler w) {c : H11 n X} (ha : classOf n X a = c)
    (S : Finset (Fin n)) (hS : mixedPowerIntegral hw a S ≠ 0)
    (hz : ∀ T : Finset (Fin n), S.card < T.card → mixedPowerIntegral hw a T = 0) :
    nefNumericalDimension hw c = S.card := by
  have he := mixedPowerIntegral_eq_of_class_eq hw
    ((h11_exists_representative c).choose_spec.trans ha.symm)
  unfold nefNumericalDimension
  apply le_antisymm
  · apply Finset.sup_le
    intro T hT
    exact le_of_not_gt (fun h ↦ (Finset.mem_filter.mp hT).2 ((he T).trans (hz T h)))
  · apply Finset.le_sup (f := Finset.card)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h ↦ hS ((he S).symm.trans h)⟩

theorem mixedPowerIntegral_univ (hw : IsKahler w) (a : ↥(closedForms n X)) :
    mixedPowerIntegral hw a Finset.univ = topPowerIntegral hw a := by
  unfold mixedPowerIntegral topPowerIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    simp only [mixedDetRatio, Finset.mem_univ, ite_true, topWedgeCoeff_self, det_transpose,
      Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      relativeDet, mul_div_assoc]

variable [Nonempty X]

/-- Every nef ray has positive leading coefficient in its numerical dimension.
No sign assumption on lower-order coefficients is required. -/
theorem nef_ray_growth (hw : IsKahler w) (ha : IsNef n X (classOf n X a)) :
    (∃ S : Finset (Fin n), S.card = nefNumericalDimension hw (classOf n X a) ∧
      0 < mixedPowerIntegral hw a S ∧
      ∀ T : Finset (Fin n), S.card < T.card → mixedPowerIntegral hw a T = 0) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      C⁻¹ * (t+1)^nefNumericalDimension hw (classOf n X a) ≤ topPowerIntegral hw (w + t • a) ∧
      topPowerIntegral hw (w + t • a) ≤ C * (t+1)^nefNumericalDimension hw (classOf n X a) := by
  obtain ⟨p,hd,he⟩ := topPowerIntegral_polynomial hw w a
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 < p.eval t := by
    rw [he]
    exact topPowerIntegral_pos_of_mem hw (kahler_ray_of_nef hw ha t ht)
  have hne : p ≠ 0 := fun h ↦ by simpa [h] using hp 0 le_rfl
  have hn := Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hne).mpr hd)
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (show p.natDegree ≤ _ by simpa using hn)
  obtain ⟨hpos,C,hC,hb⟩ := VolumeGrowth.positive_polynomial_bounds p hp
  have hl : 0 < mixedPowerIntegral hw a S := by
    have hh := coeff_topPower_polynomial hw a hd he S
    rw [hS] at hh
    exact pos_of_mul_pos_right (hpos.trans_eq hh) (Nat.cast_nonneg _)
  have hz (T : Finset (Fin n)) (hT : S.card < T.card) : mixedPowerIntegral hw a T = 0 := by
    have hle : T.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ T
    rw [hS] at hT
    have h := Polynomial.coeff_eq_zero_of_natDegree_lt hT
    rw [coeff_topPower_polynomial hw a hd he T] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_pos.mpr (Nat.choose_pos hle) : 0 < (_ : ℝ)).ne'
  have hdim := nefNumericalDimension_eq hw rfl S hl.ne' hz
  refine ⟨⟨S,hdim.symm,hl,hz⟩,C,hC,fun t ht ↦ ?_⟩
  rw [hdim,hS,← he]
  exact hb t ht

private theorem dim_le (hw : IsKahler w) (hv : IsKahler v)
    (ha : IsNef n X (classOf n X a)) :
    nefNumericalDimension hw (classOf n X a) ≤ nefNumericalDimension hv (classOf n X a) := by
  obtain ⟨A,hA,h₁⟩ := (nef_ray_growth hw ha).2
  obtain ⟨B,hB,h₂⟩ := (nef_ray_growth hv ha).2
  obtain ⟨C,hC,h₃⟩ := topPowerIntegral_nef_ray_le hw hv ha
  apply VolumeGrowth.le_of_power_bounds hA (mul_pos hC hB)
  intro t ht
  rw [mul_assoc C]
  exact (h₁ t ht).1.trans ((h₃ t ht).trans (mul_le_mul_of_nonneg_left (h₂ t ht).2 hC.le))

theorem nefNumericalDimension_independent (hw : IsKahler w) (hv : IsKahler v)
    {c : H11 n X} (hc : IsNef n X c) :
    nefNumericalDimension hw c = nefNumericalDimension hv c := by
  obtain ⟨a,rfl⟩ := h11_exists_representative c
  exact le_antisymm (dim_le hw hv hc) (dim_le hv hw hc)

theorem nefNumericalDimension_zero_iff (hw : IsKahler w)
    {c : H11 n X} (hc : IsNef n X c) :
    nefNumericalDimension hw c = 0 ↔ c = 0 := by
  obtain ⟨a,rfl⟩ := h11_exists_representative c
  obtain ⟨⟨S,hS,hp,_⟩,C,_,hb⟩ := nef_ray_growth hw hc
  constructor
  · intro h
    apply class_zero_of_bounded_kahler_ray hw (kahler_ray_of_nef hw hc) (C := C)
    intro t ht
    simpa only [h,pow_zero,mul_one] using (hb t ht).2
  · intro h
    rw [← hS]
    by_contra! hn
    exact hp.ne' (mixedPowerIntegral_zero_of_class_zero hw h S
      (Finset.card_pos.mp (Nat.pos_of_ne_zero hn)))

theorem nefNumericalDimension_full_iff (hw : IsKahler w)
    {c : H11 n X} (hc : IsNef n X c) :
    nefNumericalDimension hw c = n ↔ IsNefAndBig hw c := by
  obtain ⟨a,rfl⟩ := h11_exists_representative c
  rw [isNefAndBig_iff hw hc, ← mixedPowerIntegral_univ]
  have hu : (Finset.univ : Finset (Fin n)).card = n := by simp
  constructor
  · intro he
    obtain ⟨S,hS,hp,_⟩ := (nef_ray_growth hw hc).1
    rw [mixedPowerIntegral_card hw a (hu.trans he.symm |>.trans hS.symm)]
    exact hp
  · intro h
    refine (nefNumericalDimension_eq hw rfl _ h.ne' ?_).trans hu
    intro T hT
    exact False.elim ((not_lt_of_ge (Finset.card_le_univ T)) hT)

/-- A numerical criterion for the volume bound, for each prescribed
exponent. Applying it with the Kodaira dimension requires the additional
geometric identity of the two dimensions. -/
theorem IsKahlerRicciFlowOn.volume_growth_iff_numericalDimension
    {f : ℝ → ↥(closedForms n X)} (hf : IsKahlerRicciFlowOn w f ⊤)
    (hw : IsKahler w) (k : ℕ) :
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      C⁻¹ * (t+1)^k ≤ topPowerIntegral hw (f t) ∧
      topPowerIntegral hw (f t) ≤ C * (t+1)^k) ↔
    k = nefNumericalDimension hw (-firstChernClass w hw) := by
  obtain ⟨a,ha⟩ := h11_exists_representative (-firstChernClass w hw)
  obtain ⟨S,hS,hz,_,he⟩ := hf.canonical_growth hw ha
  rw [nefNumericalDimension_eq hw ha S hS.ne' hz]
  exact he k

/-- The same exponent along the original ray for t ≥ 1. The comparison
constant can change when the time interval or normalization changes. -/
theorem IsKahlerRicciFlowOn.large_time_growth_iff_numericalDimension
    {f : ℝ → ↥(closedForms n X)} (hf : IsKahlerRicciFlowOn w f ⊤)
    (hw : IsKahler w) (k : ℕ) :
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      C⁻¹ * t^k ≤ topPowerIntegral hw (f t) ∧ topPowerIntegral hw (f t) ≤ C * t^k) ↔
    k = nefNumericalDimension hw (-firstChernClass w hw) := by
  let d := nefNumericalDimension hw (-firstChernClass w hw)
  obtain ⟨A,hA,ha⟩ := (hf.volume_growth_iff_numericalDimension hw d).mpr rfl
  have hb : 0 < A * 2^d := by positivity
  have himp (t : ℝ) (ht : 1 ≤ t) :
      A⁻¹ * t^d ≤ topPowerIntegral hw (f t) ∧
      topPowerIntegral hw (f t) ≤ A * 2^d * t^d := by
    have ht' := zero_le_one.trans ht
    obtain ⟨l,u⟩ := ha t ht'
    rw [mul_assoc, ← mul_pow]
    refine ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht' (le_add_of_nonneg_right
      one_pos.le) d) (inv_pos.mpr hA).le).trans l, u.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d) hA.le
  constructor
  · rintro ⟨B,hB,hk⟩
    apply le_antisymm
    · exact VolumeGrowth.le_of_power_bounds hB hb fun t ht ↦
        (hk (t+1) (by linarith)).1.trans (himp _ (by linarith : 1 ≤ t+1)).2
    · exact VolumeGrowth.le_of_power_bounds hA hB fun t ht ↦
        (himp (t+1) (by linarith)).1.trans (hk _ (by linarith : 1 ≤ t+1)).2
  · intro he
    change k = d at he
    rw [he]
    refine ⟨_,hb,fun t ht ↦ ⟨?_,(himp t ht).2⟩⟩
    have hle : A ≤ A * 2^d := le_mul_of_one_le_right hA.le (one_le_pow₀ (by norm_num))
    have hu : (A * 2^d)⁻¹ ≤ A⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hA hle
    exact (mul_le_mul_of_nonneg_right hu (pow_nonneg (zero_le_one.trans ht) d)).trans
      (himp t ht).1

/-- Changing the initial Kähler metric or the solution preserves the volume
growth exponent whenever both flows are defined for all nonnegative time. -/
theorem IsKahlerRicciFlowOn.same_volume_exponents
    {f g : ℝ → ↥(closedForms n X)} (hf : IsKahlerRicciFlowOn w f ⊤)
    (hg : IsKahlerRicciFlowOn v g ⊤) (hw : IsKahler w) (hv : IsKahler v) (k : ℕ) :
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      C⁻¹ * t^k ≤ topPowerIntegral hw (f t) ∧ topPowerIntegral hw (f t) ≤ C * t^k) ↔
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      C⁻¹ * t^k ≤ topPowerIntegral hv (g t) ∧ topPowerIntegral hv (g t) ≤ C * t^k) := by
  rw [hf.large_time_growth_iff_numericalDimension hw,
    hg.large_time_growth_iff_numericalDimension hv,
    nefNumericalDimension_independent hw hv (hf.nef_of_immortal hw), firstChernClass_eq hw hv]

end KAWA
