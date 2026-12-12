module

public import LeanWorkspace.KAWA.KahlerClass
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic.FinCases

/-! # Ordinary exactness and the comparison homomorphism in KAWA §2.1

We model smooth real one-forms and closed real two-forms on the entire
complex atlas. On overlaps all charts represent the same tensor.
Off each open chart target a value of zero is used solely for storage.

The map from the (1,1) quotient into real de Rham cohomology exists on
any complex manifold. Its injectivity is equivalent to the existence of
potentials for exact real (1,1) forms. No injectivity is assumed here.
-/

public section

namespace KAWA

open Filter Set
open scoped Topology ContDiff Manifold
noncomputable section

local notation "V(" m ")" => (Fin m → ℂ)

section Spaces

variable (n : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace V(n) X]

/-- Real covector fields in local coordinates, before imposing compatibility. -/
abbrev RawOneForm := Chart n X → V(n) → (V(n) [⋀^Fin 1]→L[ℝ] ℝ)

/-- Smooth real one-forms on X as compatible local one-forms.
In the pullback law the complex derivative acts on the underlying real tangent space. -/
@[expose] def smoothOneForms : Submodule ℝ (RawOneForm n X) where
  carrier := {b |
    (∀ e z, z ∉ e.val.target → b e z = 0) ∧
    (∀ e z, z ∈ e.val.target → ContDiffAt ℝ ∞ (b e) z) ∧
    (∀ e f z, z ∈ e.val.target → e.val.symm z ∈ f.val.source →
      ∀ v : Fin 1 → V(n), b e z v = b f (f.val (e.val.symm z))
        (fderiv ℂ (f.val ∘ e.val.symm) z ∘ v))}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ contDiffAt_const, fun _ _ _ _ _ _ ↦ rfl⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨?_, fun e z hz ↦ (ha.2.1 e z hz).add (hb.2.1 e z hz), ?_⟩
    · intro e z hz
      simp only [Pi.add_apply, ha.1 e z hz, hb.1 e z hz, add_zero]
    · intro e f z hz hx v
      simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, ha.2.2 e f z hz hx,
        hb.2.2 e f z hz hx]
  smul_mem' := by
    intro c a ha
    refine ⟨?_, fun e z hz ↦ (ha.2.1 e z hz).const_smul c, ?_⟩
    · intro e z hz
      simp only [Pi.smul_apply, ha.1 e z hz, smul_zero]
    · intro e f z hz hx v
      simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, ha.2.2 e f z hz hx]

/-- All smooth closed real two-forms. No restriction of complex type is imposed. -/
@[expose] def closedRealTwoForms : Submodule ℝ (RawForm n X) where
  carrier := {a |
    (∀ e z, z ∉ e.val.target → a e z = 0) ∧
    (∀ e z, z ∈ e.val.target → ContDiffAt ℝ ∞ (a e) z ∧ extDeriv (a e) z = 0) ∧
    (∀ e f z, z ∈ e.val.target → e.val.symm z ∈ f.val.source → ∀ u v : V(n),
      a e z ![u,v] = a f (f.val (e.val.symm z))
        ![fderiv ℂ (f.val ∘ e.val.symm) z u, fderiv ℂ (f.val ∘ e.val.symm) z v])}
  zero_mem' := by
    refine ⟨fun _ _ _ ↦ rfl, ?_, fun _ _ _ _ _ _ _ ↦ rfl⟩
    intro e z _
    refine ⟨contDiffAt_const, ?_⟩
    simpa only [Pi.zero_apply, zero_smul] using extDeriv_smul (x := z) (0 : ℝ) ((0 : RawForm n X) e)
  add_mem' := by
    intro a b ha hb
    refine ⟨?_, ?_, ?_⟩
    · intro e z hz
      simp only [Pi.add_apply, ha.1 e z hz, hb.1 e z hz, add_zero]
    · intro e z hz
      obtain ⟨h, d⟩ := ha.2.1 e z hz
      obtain ⟨h', d'⟩ := hb.2.1 e z hz
      refine ⟨h.add h', ?_⟩
      rw [Pi.add_apply, extDeriv_add (h.differentiableAt (by simp))
        (h'.differentiableAt (by simp)), d, d', add_zero]
    · intro e f z hz hx u v
      simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, ha.2.2 e f z hz hx,
        hb.2.2 e f z hz hx]
  smul_mem' := by
    intro c a ha
    refine ⟨?_, ?_, ?_⟩
    · intro e z hz
      simp only [Pi.smul_apply, ha.1 e z hz, smul_zero]
    · intro e z hz
      obtain ⟨h, d⟩ := ha.2.1 e z hz
      refine ⟨h.const_smul c, ?_⟩
      rw [Pi.smul_apply, extDeriv_smul, d, smul_zero]
    · intro e f z hz hx u v
      simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, ha.2.2 e f z hz hx]

/-- A closed real (1,1) form is in particular a closed real two-form. -/
@[expose] def forgetFormType : ↥(closedForms n X) →ₗ[ℝ] ↥(closedRealTwoForms n X) where
  toFun a := ⟨a.val, a.property.1, fun e z hz ↦
    ⟨(a.property.2.1 e z hz).1, (a.property.2.1 e z hz).2.1⟩, a.property.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Spaces

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]

/-- Exactness in Lemma 2.1 means a single global smooth primitive, with
the usual real exterior derivative in every chart. -/
@[expose] def IsExactForm (a : ↥(closedForms n X)) : Prop :=
  ∃ b : ↥(smoothOneForms n X), ∀ e z, z ∈ e.val.target → a.val e z = extDeriv (b.val e) z

section Exterior

private def rawExterior (b : ↥(smoothOneForms n X)) : RawForm n X := by
  classical
  exact fun e z ↦ if z ∈ e.val.target then extDeriv (b.val e) z else 0

private theorem rawExterior_apply (b : ↥(smoothOneForms n X)) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    rawExterior b e z = extDeriv (b.val e) z := by
  simp only [rawExterior, ite_eq_left hz]

variable [IsManifold 𝓘(ℂ, V(n)) ω X]

private theorem oneForm_pullback (b : ↥(smoothOneForms n X)) (e f : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) :
    b.val e =ᶠ[𝓝 z] fun y ↦
      (b.val f ((f.val ∘ e.val.symm) y)).compContinuousLinearMap
        (fderiv ℝ (f.val ∘ e.val.symm) y) := by
  filter_upwards [e.val.open_target.eventually_mem hz,
    (e.val.continuousAt_symm hz).tendsto.eventually (f.val.open_source.eventually_mem hx)]
    with y hy hy'
  have h := (chart_change_contDiffAt e f hy hy').differentiableAt (by simp)
  rw [h.fderiv_restrictScalars ℝ]
  exact ContinuousAlternatingMap.ext (b.property.2.2 e f y hy hy')

private theorem rawExterior_mem (b : ↥(smoothOneForms n X)) :
    rawExterior b ∈ closedRealTwoForms n X := by
  refine ⟨?_, ?_, ?_⟩
  · intro e z hz
    simp only [rawExterior, ite_eq_right hz]
  · intro e z hz
    have h := b.property.2.1 e z hz
    have he : rawExterior b e =ᶠ[𝓝 z] extDeriv (b.val e) :=
      (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ rawExterior_apply b e hy
    have hd : ContDiffAt ℝ ∞ (extDeriv (b.val e)) z := by
      exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V(n) ℝ
        (n := 1)).contDiff.contDiffAt.comp z (h.fderiv_right (m := ∞) (by simp))
    refine ⟨hd.congr_of_eventuallyEq he, ?_⟩
    rw [he.extDeriv_eq]
    exact extDeriv_extDeriv_apply h (by simp)
  · intro e f z hz hx u v
    let F := f.val ∘ e.val.symm
    have hf := f.val.map_source hx
    have hF := chart_change_contDiffAt e f hz hx
    have hb : DifferentiableAt ℝ (b.val f) (F z) :=
      (b.property.2.1 f (F z) hf).differentiableAt (by simp)
    rw [rawExterior_apply b e hz, rawExterior_apply b f hf,
      (oneForm_pullback b e f hz hx).extDeriv_eq,
      extDeriv_pullback hb (hF.restrict_scalars ℝ) (by simp),
      (hF.differentiableAt (by simp)).fderiv_restrictScalars ℝ]
    have he : fderiv ℂ F z ∘ ![u,v] = ![fderiv ℂ F z u, fderiv ℂ F z v] := by
      funext i
      fin_cases i <;> rfl
    exact congrArg (extDeriv (b.val f) (F z)) he

variable (n X) in
/-- Exterior differentiation of real one-forms. Smoothness, the identity
`d² = 0` and compatibility of the derivative with pullback are proved above. -/
def exteriorDerivative :
    ↥(smoothOneForms n X) →ₗ[ℝ] ↥(closedRealTwoForms n X) where
  toFun b := ⟨rawExterior b, rawExterior_mem b⟩
  map_add' a b := by
    apply Subtype.ext
    change rawExterior (a + b) = rawExterior a + rawExterior b
    funext e z
    by_cases hz : z ∈ e.val.target
    · rw [Pi.add_apply, Pi.add_apply, rawExterior_apply _ e hz, rawExterior_apply _ e hz,
        rawExterior_apply _ e hz]
      exact extDeriv_add ((a.property.2.1 e z hz).differentiableAt (by simp))
        ((b.property.2.1 e z hz).differentiableAt (by simp))
    · simp only [rawExterior, Pi.add_apply, ite_eq_right hz, add_zero]
  map_smul' c a := by
    apply Subtype.ext
    change rawExterior (c • a) = c • rawExterior a
    funext e z
    by_cases hz : z ∈ e.val.target
    · rw [Pi.smul_apply, Pi.smul_apply, rawExterior_apply _ e hz, rawExterior_apply _ e hz]
      exact extDeriv_smul c (a.val e)
    · simp only [rawExterior, Pi.smul_apply, ite_eq_right hz, smul_zero]

theorem exteriorDerivative_apply (b : ↥(smoothOneForms n X)) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    (exteriorDerivative n X b).val e z = extDeriv (b.val e) z :=
  rawExterior_apply b e hz

end Exterior

section Exact

namespace IsExactForm

variable {a b : ↥(closedForms n X)}

theorem zero : IsExactForm (0 : ↥(closedForms n X)) := by
  refine ⟨0, fun e z _ ↦ ?_⟩
  change 0 = extDeriv ((0 : RawOneForm n X) e) z
  simpa only [Pi.zero_apply, zero_smul] using
    (extDeriv_smul (x := z) (0 : ℝ) ((0 : RawOneForm n X) e)).symm

theorem add (ha : IsExactForm a) (hb : IsExactForm b) : IsExactForm (a + b) := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  refine ⟨p + q, fun e z hz ↦ ?_⟩
  change a.val e z + b.val e z = extDeriv (p.val e + q.val e) z
  rw [hp e z hz, hq e z hz,
    extDeriv_add ((p.property.2.1 e z hz).differentiableAt (by simp))
      ((q.property.2.1 e z hz).differentiableAt (by simp))]

theorem smul (ha : IsExactForm a) (c : ℝ) : IsExactForm (c • a) := by
  obtain ⟨p, hp⟩ := ha
  refine ⟨c • p, fun e z hz ↦ ?_⟩
  change c • a.val e z = extDeriv (c • p.val e) z
  rw [hp e z hz, extDeriv_smul]

theorem neg (ha : IsExactForm a) : IsExactForm (-a) := by
  exact (neg_one_smul ℝ a) ▸ ha.smul (-1)

theorem sub (ha : IsExactForm a) (hb : IsExactForm b) : IsExactForm (a - b) := by
  exact (sub_eq_add_neg a b).symm ▸ ha.add hb.neg

end IsExactForm

variable (n X) in
/-- Exact forms among the closed real forms of type (1,1). -/
@[expose] def exactForms : Submodule ℝ ↥(closedForms n X) where
  carrier := {a | IsExactForm a}
  zero_mem' := IsExactForm.zero
  add_mem' := by
    intro a b ha hb
    exact IsExactForm.add ha hb
  smul_mem' := fun c _ h ↦ IsExactForm.smul h c

end Exact

section Potentials

private def rawDC (φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯) : RawOneForm n X := by
  classical
  exact fun e z ↦ if z ∈ e.val.target then
    dC (Fin n) (fderiv ℝ (φ ∘ e.val.symm) z) else 0

private theorem rawDC_apply (φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) :
    rawDC φ e z = dC (Fin n) (fderiv ℝ (φ ∘ e.val.symm) z) := by
  simp only [rawDC, ite_eq_left hz]

variable [IsManifold 𝓘(ℂ, V(n)) ω X]

private theorem rawDC_mem (φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯) :
    rawDC φ ∈ smoothOneForms n X := by
  refine ⟨?_, ?_, ?_⟩
  · intro e z hz
    simp only [rawDC, ite_eq_right hz]
  · intro e z hz
    have he : rawDC φ e =ᶠ[𝓝 z] dC (Fin n) ∘ fderiv ℝ (φ ∘ e.val.symm) :=
      (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ rawDC_apply φ e hy
    exact ((dC (Fin n)).contDiff.contDiffAt.comp z
      ((smooth_in_chart φ e hz).fderiv_right (m := ∞) (by simp))).congr_of_eventuallyEq he
  · intro e f z hz hx v
    have hf := f.val.map_source hx
    have he : φ ∘ e.val.symm =ᶠ[𝓝 z] (φ ∘ f.val.symm) ∘ (f.val ∘ e.val.symm) := by
      filter_upwards [(e.val.continuousAt_symm hz).tendsto.eventually
        (f.val.open_source.eventually_mem hx)] with y hy
      simp only [Function.comp_apply, f.val.left_inv hy]
    have hd := ((chart_change_contDiffAt e f hz hx).differentiableAt
      (by simp)).hasFDerivAt.restrictScalars ℝ
    have hp := (smooth_in_chart φ f hf).differentiableAt (by simp)
    rw [rawDC_apply φ e hz, rawDC_apply φ f hf, he.fderiv_eq,
      (hp.hasFDerivAt.comp z hd).fderiv, dC_apply, dC_apply,
      ContinuousLinearMap.comp_apply, Function.comp_apply]
    change (-1 / 2 : ℝ) * fderiv ℝ (φ ∘ f.val.symm) (f.val (e.val.symm z))
      (fderiv ℂ (f.val ∘ e.val.symm) z (Complex.I • v 0)) = _
    rw [map_smul]

variable (n X) in
/-- The global real one-form `dᶜφ`, linear in the smooth real potential. -/
def globalDC :
    C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯ →ₗ[ℝ] ↥(smoothOneForms n X) where
  toFun φ := ⟨rawDC φ, rawDC_mem φ⟩
  map_add' φ ψ := by
    apply Subtype.ext
    change rawDC (φ + ψ) = rawDC φ + rawDC ψ
    funext e z
    by_cases hz : z ∈ e.val.target
    · rw [Pi.add_apply, Pi.add_apply, rawDC_apply _ e hz, rawDC_apply _ e hz,
        rawDC_apply _ e hz]
      change dC (Fin n) (fderiv ℝ ((φ ∘ e.val.symm) + (ψ ∘ e.val.symm)) z) = _
      rw [fderiv_add ((smooth_in_chart φ e hz).differentiableAt (by simp))
        ((smooth_in_chart ψ e hz).differentiableAt (by simp)), map_add]
    · simp only [rawDC, Pi.add_apply, ite_eq_right hz, add_zero]
  map_smul' c φ := by
    apply Subtype.ext
    change rawDC (c • φ) = c • rawDC φ
    funext e z
    by_cases hz : z ∈ e.val.target
    · rw [Pi.smul_apply, Pi.smul_apply, rawDC_apply _ e hz, rawDC_apply _ e hz]
      change dC (Fin n) (fderiv ℝ (c • (φ ∘ e.val.symm)) z) = _
      rw [fderiv_const_smul_field, Pi.smul_apply, map_smul]
    · simp only [rawDC, Pi.smul_apply, ite_eq_right hz, smul_zero]

/-- The normalization on tangent vectors is `-dφ(iv)/2`. -/
theorem globalDC_apply (φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) (v : Fin 1 → V(n)) :
    (globalDC n X φ).val e z v =
      (-1 / 2 : ℝ) * fderiv ℝ (φ ∘ e.val.symm) z (Complex.I • v 0) := by
  change rawDC φ e z v = _
  rw [rawDC_apply φ e hz, dC_apply]

end Potentials

section Cohomology

variable [IsManifold 𝓘(ℂ, V(n)) ω X]

private theorem derivative_eq_iff (b : ↥(smoothOneForms n X)) (a : ↥(closedForms n X)) :
    exteriorDerivative n X b = forgetFormType n X a ↔
      ∀ e z, z ∈ e.val.target → a.val e z = extDeriv (b.val e) z := by
  constructor
  · intro he e z hz
    rw [← exteriorDerivative_apply b e hz, he]
    rfl
  · intro h
    apply Subtype.ext
    funext e z
    change (exteriorDerivative n X b).val e z = a.val e z
    by_cases hz : z ∈ e.val.target
    · rw [exteriorDerivative_apply b e hz, h e z hz]
    · rw [(exteriorDerivative n X b).property.1 e z hz, a.property.1 e z hz]

/-- The chartwise definition agrees with membership in the range of the
real exterior derivative, after forgetting the complex type. -/
theorem isExactForm_iff_mem_range (a : ↥(closedForms n X)) :
    IsExactForm a ↔ forgetFormType n X a ∈ (exteriorDerivative n X).range := by
  rw [LinearMap.mem_range]
  exact exists_congr fun b ↦ (derivative_eq_iff b a).symm

/-- The equality `d(dᶜφ) = i∂∂̄φ` in the space of real two-forms. -/
theorem exteriorDerivative_globalDC (φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯) :
    exteriorDerivative n X (globalDC n X φ) = forgetFormType n X (ddC n X φ) := by
  refine (derivative_eq_iff _ _).mpr fun e z hz ↦ ?_
  have he : (globalDC n X φ).val e =ᶠ[𝓝 z]
      fun y ↦ dC (Fin n) (fderiv ℝ (φ ∘ e.val.symm) y) :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ rawDC_apply φ e hy
  rw [ddC_apply φ e hz, he.extDeriv_eq]

/-- Every potential produces an ordinary exact form with primitive dᶜφ. -/
theorem isExactForm_ddC (φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsExactForm (ddC n X φ) :=
  (isExactForm_iff_mem_range _).mpr ⟨globalDC n X φ, exteriorDerivative_globalDC φ⟩

variable (n X) in
/-- Every form produced by a potential is exact. -/
theorem ddC_range_le_exactForms : (ddC n X).range ≤ exactForms n X := by
  intro a ha
  obtain ⟨φ, rfl⟩ := LinearMap.mem_range.mp ha
  exact isExactForm_ddC φ

variable (n X) in
/-- The real degree-two de Rham quotient. All closed two-forms occur in the
numerator, and every smooth one-form contributes to the denominator. -/
abbrev deRhamH2 := RealQuotient (E := ↥(closedRealTwoForms n X))
  (exteriorDerivative n X).range

variable (n X) in
/-- The de Rham class of a closed real two-form. -/
abbrev deRhamClass :=
  Submodule.mkQ (R := ℝ) (M := ↥(closedRealTwoForms n X)) (exteriorDerivative n X).range

/-- The inclusion of closed real (1,1) forms sends the denominator into
the range of exterior differentiation. -/
theorem ddC_range_le_exteriorDerivative_comap :
    (ddC n X).range ≤ (exteriorDerivative n X).range.comap (forgetFormType n X) := by
  intro a ha
  obtain ⟨φ, rfl⟩ := LinearMap.mem_range.mp ha
  exact ⟨globalDC n X φ, exteriorDerivative_globalDC φ⟩

variable (n X) in
/-- The natural comparison map to real de Rham cohomology. -/
@[expose] def h11ToDeRham :=
  Submodule.mapQ (R := ℝ) (R₂ := ℝ) (τ₁₂ := RingHom.id ℝ)
    (M := ↥(closedForms n X)) (M₂ := ↥(closedRealTwoForms n X))
    (ddC n X).range (exteriorDerivative n X).range (forgetFormType n X)
      ddC_range_le_exteriorDerivative_comap

/-- Action of the comparison map on a representative. -/
theorem h11ToDeRham_apply (a : ↥(closedForms n X)) :
    h11ToDeRham n X (classOf n X a) = deRhamClass n X (forgetFormType n X a) := rfl

/-- The comparison class vanishes precisely for ordinary exact forms. -/
theorem h11ToDeRham_eq_zero_iff (a : ↥(closedForms n X)) :
    h11ToDeRham n X (classOf n X a) = 0 ↔ IsExactForm a := by
  rw [h11ToDeRham_apply, isExactForm_iff_mem_range]
  exact Submodule.Quotient.mk_eq_zero _

/-- Ordinary exactness is independent of the choice of (1,1) representative. -/
theorem isExactForm_iff_of_class_eq {a b : ↥(closedForms n X)}
    (h : classOf n X a = classOf n X b) : IsExactForm a ↔ IsExactForm b := by
  rw [← h11ToDeRham_eq_zero_iff, ← h11ToDeRham_eq_zero_iff, h]

private theorem h11_zero_iff (a : ↥(closedForms n X)) :
    classOf n X a = 0 ↔
      ∃ φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯, a = ddC n X φ := by
  rw [← map_zero (classOf n X), class_eq_iff]
  simp only [zero_add]

variable (n X) in
/-- Injectivity is equivalent to the existence assertion in the
∂∂̄-lemma for X. The equivalence uses no Kähler assumption and does not
assert that either condition holds on an arbitrary complex manifold. -/
theorem h11ToDeRham_injective_iff :
    Function.Injective (h11ToDeRham n X) ↔
      ∀ a : ↥(closedForms n X), IsExactForm a →
        ∃ φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯, a = ddC n X φ := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h a ha
    exact (h11_zero_iff a).mp (h _ ((h11ToDeRham_eq_zero_iff a).mpr ha))
  · intro h c
    obtain ⟨a⟩ := c
    intro ha
    exact (h11_zero_iff a).mpr (h a ((h11ToDeRham_eq_zero_iff a).mp ha))

end Cohomology

end
end KAWA
