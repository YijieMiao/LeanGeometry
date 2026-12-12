module

public import LeanWorkspace.KAWA.KahlerCoordinates
public import LeanWorkspace.KAWA.FlowBound

/-!
# Positive time windows and intrinsic solution paths for KAWA (1.1)

A metric path here has domain [0,T) and codomain the Kähler metrics.
The differential equation is invariant under all extensions used for
Lean's within derivative. Integral potentials have no values off the interval.
-/

public section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
variable [IsManifold 𝓘(ℂ, V(n)) ω X]
variable [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯
variable {T : ℝ} {w : ℝ → ↥(closedForms n X)} {w₀ χ : ↥(closedForms n X)}


theorem flow_congr {v : ℝ → ↥(closedForms n X)} (hT : 0 < T)
    (hw : IsKahlerRicciFlow w₀ w T) (he : EqOn v w (Ico 0 T)) :
    IsKahlerRicciFlow w₀ v T := by
  obtain ⟨hs, h0, hp, hd⟩ := hw
  have hv : ∀ t ∈ Ico 0 T, IsKahler (v t) := by
    intro t ht
    rw [he ht]
    exact hp t ht
  refine ⟨?_, (he (show (0 : ℝ) ∈ Ico 0 T from ⟨le_rfl, hT⟩)).trans h0, hv, ?_⟩
  · intro e t z ht hz
    obtain ⟨G, hG, hEq⟩ := hs e t z ht hz
    refine ⟨G, hG, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hEq] with p h h'
    rw [he h.1, h']
  · intro t ht e z hz
    have hr : ricciForm (v t) (hv t ht) = ricciForm (w t) (hp t ht) := by
      exact (show ∀ (a b : ↥(closedForms n X)) (ha : IsKahler a) (hb : IsKahler b),
        a = b → ricciForm a ha = ricciForm b hb from
          fun _ _ _ _ h ↦ by subst h; rfl) _ _ _ _ (he ht)
    rw [hr]
    apply (hd t ht e z hz).congr_of_eventuallyEq_of_mem _ ht
    filter_upwards [self_mem_nhdsWithin] with s hs'
    rw [he hs']

/-- Equation (1.1) on the actual positive time interval. -/
@[expose] def SolvesKRF (_hT : 0 < T) (g₀ : KahlerMetric n X)
    (g : Ico 0 T → KahlerMetric n X) : Prop :=
  ∃ v : ℝ → ↥(closedForms n X), (∀ t (ht : t ∈ Ico 0 T), v t = (g ⟨t, ht⟩).val) ∧
    IsKahlerRicciFlow g₀.val v T

/-- Every extension yields the same condition. -/
theorem solvesKRF_iff (hT : 0 < T) (g₀ : KahlerMetric n X) (g : Ico 0 T → KahlerMetric n X)
    (he : ∀ t (ht : t ∈ Ico 0 T), w t = (g ⟨t, ht⟩).val) :
    SolvesKRF hT g₀ g ↔ IsKahlerRicciFlow g₀.val w T := by
  constructor
  · rintro ⟨v, hv, h⟩
    exact flow_congr hT h fun t ht ↦ (he t ht).trans (hv t ht).symm
  · exact fun h ↦ ⟨w, he, h⟩

variable {hT : 0 < T} {g₀ : KahlerMetric n X} {g b : Ico 0 T → KahlerMetric n X}

/-- Equality as maps on [0,T), with no ambient extension in the conclusion. -/
theorem solvesKRF_unique (hg : SolvesKRF hT g₀ g) (hb : SolvesKRF hT g₀ b) : g = b := by
  obtain ⟨v, hv, hs⟩ := hg
  obtain ⟨u, hu, ht⟩ := hb
  funext t
  apply Subtype.ext
  exact (hv _ t.property).symm.trans ((kahlerRicciFlow_unique hs ht _ t.property).trans
    (hu _ t.property))

/-- Only in-domain values are used. Any ambient representative yields
exactly the same integral in the next theorem. -/
@[expose] noncomputable def intervalPotential (hg : SolvesKRF hT g₀ g)
    (Ω : PositiveVolume n X) (t : Ico 0 T) : FunR :=
  ⟨fun x ↦ ∫ s in (0 : ℝ)..t.val, kahlerLog (hg.choose s) Ω x,
    smooth_spatialPrimitive (f := fun p ↦ kahlerLog (hg.choose p.2) Ω p.1)
      (kahlerLog_smooth hg.choose_spec.2.2.2.choose Ω)
      (hg.choose_spec.2.1.continuousOn_iteratedFDeriv_kahlerLog hg.choose_spec.2.2.2.choose Ω)
      t.val t.property⟩

theorem intervalPotential_eq (hg : SolvesKRF hT g₀ g) (Ω : PositiveVolume n X)
    (t : Ico 0 T) : intervalPotential hg Ω t =
      flowPotential hg.choose_spec.2.1 hg.choose_spec.2.2.2.choose Ω t.val :=
  ContMDiffMap.ext fun x ↦ (flowPotential_apply _ _ Ω t.property x).symm

theorem intervalPotential_integral (hg : SolvesKRF hT g₀ g) (Ω : PositiveVolume n X)
    (t : Ico 0 T) (x : X) (he : ∀ s (hs : s ∈ Ico 0 T), w s = (g ⟨s, hs⟩).val) :
    intervalPotential hg Ω t x = ∫ s in (0 : ℝ)..t.val, kahlerLog (w s) Ω x := by
  rw [intervalPotential_eq, flowPotential_apply _ _ Ω t.property]
  apply intervalIntegral.integral_congr
  intro s hs
  have hi := primitive_interval t.property hs
  change kahlerLog (hg.choose s) Ω x = kahlerLog (w s) Ω x
  rw [he s hi, hg.choose_spec.1 s hi]

theorem intervalPotential_representation (hg : SolvesKRF hT g₀ g) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (t : Ico 0 T) :
    (g t).val = g₀.val + t.val • χ + ddC n X (intervalPotential hg Ω t) := by
  rw [intervalPotential_eq]
  exact (hg.choose_spec.1 _ t.property).symm.trans (hg.choose_spec.2.potential_form Ω hχ t.property)

/-- No extension, even of the scalar integrand, can affect the result. -/
theorem intervalPotential_eq_integral_of_eqOn (hg : SolvesKRF hT g₀ g) (Ω : PositiveVolume n X)
    (t : Ico 0 T) (x : X) (q : ℝ → ℝ)
    (hq : ∀ s (hs : s ∈ Icc 0 t.val),
      q s = (g ⟨s, hs.1, hs.2.trans_lt t.property.2⟩).kahlerLog Ω x) :
    intervalPotential hg Ω t x = ∫ s in (0 : ℝ)..t.val, q s := by
  rw [intervalPotential_integral hg Ω t x hg.choose_spec.1]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le t.property.1]
  intro s hs
  change kahlerLog (hg.choose s) Ω x = q s
  rw [hq s hs, KahlerMetric.kahlerLog_eq, hg.choose_spec.1 s ⟨hs.1, hs.2.trans_lt t.property.2⟩]

end KAWA
