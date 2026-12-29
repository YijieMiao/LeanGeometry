module

public import RIntrinsic
public import CTLogFlow
public import LeanGeometry.Geometry.Complex.Irreducible

/-! # Null locus from regular-part integrals

The set is defined without any flow or modification. Resolution is a
separate geometric input used to compare the chart integral to a compact
one. The dimension convention uses existence of a submanifold patch.
-/

public section
noncomputable section
namespace KAWA.CT
open Function Filter Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ComplexOrder MatrixOrder
set_option maxHeartbeats 2600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

universe u
variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ,Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α β : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "Q" => (Fin n → ℂ)

/-- Formula (2.4), with dimension specified by a nonempty regular part.
No summability or resolution claim is implicit in the definition. -/
@[expose] def integralNull (α : ↥(closedForms n X)) : Set X :=
  {x | ∃ (m : ℕ) (V : Set X), 0 < m ∧ IsIrreducibleAnalyticSubvariety Q V ∧
    (regularPart (n := n) m V).Nonempty ∧ x ∈ V ∧ regularIntegral m V α = 0}

/-- Geometric witnesses for resolving the reduced subvariety, including
a compact Kähler source. No integral or flow hypotheses occur here. -/
structure KahlerModification (m : ℕ) (V : Set X) where
  Y : Type u
  [top : TopologicalSpace Y]
  [charts : ChartedSpace (Fin m → ℂ) Y]
  [man : IsManifold 𝓘(ℂ,Fin m → ℂ) ω Y]
  [haus : T2Space Y]
  [compact : CompactSpace Y]
  [connected : PreconnectedSpace Y]
  b : ↥(closedForms m Y)
  positive : IsKahler b
  f : C^ω⟮𝓘(ℂ,Fin m → ℂ), Y; 𝓘(ℂ,Q), X⟯
  D : Set Y
  r : X → Y
  regular : OverRegular V f D r

/-- Resolution input, separated from any choice of class. -/
@[expose] def HasModifications (n : ℕ) (X : Type u) [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ,Fin n → ℂ) ω X]
    [T2Space X] [CompactSpace X] : Prop :=
  ∀ (m : ℕ) (V : Set X), 0 < m → IsIrreducibleAnalyticSubvariety (Fin n → ℂ) V →
    (regularPart (n := n) m V).Nonempty → Nonempty (KahlerModification (n := n) m V)

theorem integralNull_class (hr : HasModifications n X)
    (hc : classOf n X α = classOf n X β) : integralNull α = integralNull β := by
  have aux (a b : ↥(closedForms n X)) (h : classOf n X a = classOf n X b) :
      integralNull a ⊆ integralNull b := by
    rintro x ⟨m,V,hm,hV,ho,hx,hz⟩
    obtain ⟨R⟩ := hr m V hm hV ho
    let := R.top
    let := R.charts
    let := R.man
    let := R.haus
    let := R.compact
    let := R.connected
    exact ⟨m,V,hm,hV,ho,hx,(regularIntegral_class R.positive R.regular h).symm.trans hz⟩
  exact Subset.antisymm (aux _ _ hc) (aux _ _ hc.symm)

/-- KAWA p. 30, the reverse inclusion. The exceptional fibres are
retained, without any smoothness hypothesis on the subvariety itself. -/
theorem integralNull_subset_singular (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T)
    (ht : 0 < T) (hα : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp)
    (hr : HasModifications n X) :
    integralNull α ⊆ singularitySet w T := by
  rintro x ⟨m,V,hm,hV,ho,hx,hz⟩
  obtain ⟨R⟩ := hr m V hm hV ho
  let := R.top
  let := R.charts
  let := R.man
  let := R.haus
  let := R.compact
  let := R.connected
  exact singular_of_regular_zero hp hw ht R.positive R.regular hα hz hx

/-- In the presence of modifications, a positive logarithmic model whose
poles lie in the null locus automatically has exactly that locus as poles.
Only one inclusion is an input. -/
theorem flow_on_regular_complement (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T)
    (ht : 0 < T) (hα : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp)
    (hr : HasModifications n X) {u : X → WithBot ℝ} {c : ℝ}
    (hm : ∀ x, LogModelAt n u x) (hc : 0 < c) (hl : ∀ x, UpperLeviAt p α c u x)
    (hsub : {x | u x = ⊥} ⊆ integralNull α) {x₀ : X} (hx : u x₀ ≠ ⊥) :
    singularitySet w T = integralNull α ∧ integralNull α = {x | u x = ⊥} ∧
    IsAnalyticSubvariety Q (singularitySet w T) ∧
    ∃ U : Opens X, (U : Set X) = (integralNull α)ᶜ ∧ x₀ ∈ U ∧
      ∃ (_hU : Nonempty U) (g : ↥(closedForms n U)), OpenDomain.IsKahler g ∧ SmoothTerminalOn U w T g := by
  obtain ⟨ha,hs,hloc⟩ := flow_from_model hp hw ht hα hm hc hl
  have hN := integralNull_subset_singular hp hw ht hα hr
  have he := Subset.antisymm (hN.trans hs) hsub
  have he' := Subset.antisymm (hs.trans hsub) hN
  let U : Opens X := ⟨(integralNull α)ᶜ,(show IsClosed (integralNull α) from he.symm ▸ ha.1).isOpen_compl⟩
  have hx' : x₀ ∈ U := fun h ↦ hx ((hN.trans hs) h)
  let non : Nonempty U := ⟨⟨x₀,hx'⟩⟩
  exact ⟨he',he,(he'.trans he).symm ▸ ha,U,rfl,hx',non,
    hloc U (fun _ h hz ↦ h (hsub hz))⟩

end KAWA.CT
