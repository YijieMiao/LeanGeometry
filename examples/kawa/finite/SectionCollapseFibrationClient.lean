module

import SectionCollapsePotential
import Mathlib.Util.AssertNoSorry

/-! # Clients for KAWA (4.6) and the corresponding potential estimate -/

noncomputable section
namespace KAWA
open Set Filter Matrix
open scoped ContDiff Manifold Topology ENNReal ComplexOrder
local notation "V(" d ")" => (Fin d → ℂ)
local notation "J(" d ")" => 𝓘(ℂ,V(d))
variable {n m : ℕ} {X Y : Type*}
  [TopologicalSpace X] [ChartedSpace V(n) X] [IsManifold J(n) ω X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [ChartedSpace V(m) Y] [IsManifold J(m) ω Y]
  {b a : ↥(closedForms n X)} {q : ↥(closedForms m Y)}
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable (g : C^ω⟮J(n), X; J(m), Y⟯)

example (p : ↥(closedForms m Y)) : ↥(closedForms n X) := holomorphicPull g p

example (p : ↥(closedForms m Y)) (e : Chart n X) (f : Chart m Y)
    {z : V(n)} (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source)
    (u v : V(n)) :
    (holomorphicPull g p).val e z ![u,v] = p.val f (f.val (g (e.val.symm z)))
      ![fderiv ℂ (f.val ∘ g ∘ e.val.symm) z u, fderiv ℂ (f.val ∘ g ∘ e.val.symm) z v] :=
  holomorphicPull_eval g p e f hz hx u v

example (p : ↥(closedForms m Y)) (e : Chart n X) (f : Chart m Y)
    {z : V(n)} (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source) :
    let D := LinearMap.toMatrix' (fderiv ℂ (f.val ∘ g ∘ e.val.symm) z).toLinearMap
    metricMatrix (holomorphicPull g p) e z = Dᴴ * metricMatrix p f (f.val (g (e.val.symm z))) * D :=
  metricMatrix_holomorphicPull g p e f hz hx

example (u : C^∞⟮𝓘(ℝ,V(m)), Y; 𝓘(ℝ,ℝ), ℝ⟯) :
    ∃ v : C^∞⟮𝓘(ℝ,V(n)), X; 𝓘(ℝ,ℝ), ℝ⟯, (∀ x, v x = u (g x)) ∧
      holomorphicPull g (ddC m Y u) = ddC n X v :=
  holomorphicPull_ddC g u

example : H11 m Y →ₗ[ℝ] H11 n X := holomorphicPullClass g

example (p : ↥(closedForms m Y)) :
    holomorphicPullClass g (classOf m Y p) = classOf n X (holomorphicPull g p) :=
  holomorphicPullClass_apply g p

example (p p' : ↥(closedForms m Y)) (he : classOf m Y p = classOf m Y p') :
    classOf n X (holomorphicPull g p) = classOf n X (holomorphicPull g p') := by
  rw [← holomorphicPullClass_apply,← holomorphicPullClass_apply,he]

example (hb : IsKahler b)
    (hlocal : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ∃ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℂ) (L : Matrix (Fin k) (Fin n) ℂ),
        A.PosDef ∧ L.rank < n ∧ metricMatrix a e z = Lᴴ * A * L) :
    IsNef n X (classOf n X a) ∧ topPowerIntegral hb a = 0 :=
  nef_and_zero_of_local_pullback hb hlocal

example [Nonempty X] (hb : IsKahler b) {s : ℝ} (hs : 0 < s)
    (hc : classOf n X b = s • firstChernClass b hb + classOf n X a)
    (hlocal : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ∃ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℂ) (L : Matrix (Fin k) (Fin n) ℂ),
        A.PosDef ∧ L.rank < n ∧ metricMatrix a e z = Lᴴ * A * L) :
    let T := s / (2 * Real.pi)
    0 < T ∧ flowTime b = ENNReal.ofReal T ∧
      (∀ t : ℝ, 0 ≤ t →
        (classOf n X b - (2 * Real.pi * t) • firstChernClass b hb ∈ kahlerCone n X ↔ t < T)) ∧
      classOf n X b - (2 * Real.pi * T) • firstChernClass b hb = classOf n X a ∧
      IsNef n X (classOf n X a) ∧ classOf n X a ∉ kahlerCone n X ∧
      topPowerIntegral hb a = 0 ∧
      (∃ w, IsForwardMaximal b w (ENNReal.ofReal T)) ∧
      ∀ w, IsForwardMaximal b w (ENNReal.ofReal T) →
        (∀ t ∈ Ico 0 T, classOf n X (w t) =
          classOf n X a + (s - 2 * Real.pi * t) • firstChernClass b hb ∧
          classOf n X (w t) = (1 - 2 * Real.pi * t / s) • classOf n X b +
            (2 * Real.pi * t / s) • classOf n X a) ∧
        (letI := moduleTopology ℝ (H11 n X)
         Tendsto (fun t ↦ classOf n X (w t)) (𝓝[<] T) (𝓝 (classOf n X a))) ∧
        (¬ ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hb w t) ∧
        Tendsto (flowVol hb w) (𝓝[<] T) (𝓝 0) ∧ singularitySet w T = univ :=
  collapse_of_local_pullback hb hs hc hlocal

variable [CompactSpace Y] [T2Space Y]

example [Nonempty X] (hd : m < n) (hb : IsKahler b) (hq : IsKahler q)
    {s : ℝ} (hs : 0 < s)
    (hc : classOf n X b = s • firstChernClass b hb + holomorphicPullClass g (classOf m Y q)) :
    let T := s / (2 * Real.pi)
    0 < T ∧ flowTime b = ENNReal.ofReal T ∧
      (∀ t : ℝ, 0 ≤ t →
        (classOf n X b - (2 * Real.pi * t) • firstChernClass b hb ∈ kahlerCone n X ↔ t < T)) ∧
      classOf n X b - (2 * Real.pi * T) • firstChernClass b hb = holomorphicPullClass g (classOf m Y q) ∧
      IsNef n X (holomorphicPullClass g (classOf m Y q)) ∧ holomorphicPullClass g (classOf m Y q) ∉ kahlerCone n X ∧
      topPowerIntegral hb (holomorphicPull g q) = 0 ∧
      (∃ w, IsForwardMaximal b w (ENNReal.ofReal T)) ∧
      ∀ w, IsForwardMaximal b w (ENNReal.ofReal T) →
        (∀ t ∈ Ico 0 T, classOf n X (w t) =
          holomorphicPullClass g (classOf m Y q) + (s - 2 * Real.pi * t) • firstChernClass b hb ∧
          classOf n X (w t) = (1 - 2 * Real.pi * t / s) • classOf n X b +
            (2 * Real.pi * t / s) • holomorphicPullClass g (classOf m Y q)) ∧
        (letI := moduleTopology ℝ (H11 n X)
         Tendsto (fun t ↦ classOf n X (w t)) (𝓝[<] T) (𝓝 (holomorphicPullClass g (classOf m Y q)))) ∧
        (¬ ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hb w t) ∧
        Tendsto (flowVol hb w) (𝓝[<] T) (𝓝 0) ∧ singularitySet w T = univ :=
  collapse_of_fibration_class g hd hb hq hs hc

example (hb : IsKahler b) (hq : IsKahler q)
    (hc : classOf n X a = holomorphicPullClass g (classOf m Y q)) :
    HasBoundedPotential b a :=
  bounded_potential_of_holomorphic_pull g hb hq hc

example [Nonempty X] (hd : m < n) (hb : IsKahler b) (hq : IsKahler q)
    {s : ℝ} (hs : 0 < s)
    (hc : classOf n X b = s • firstChernClass b hb + holomorphicPullClass g (classOf m Y q)) :
    let T := s / (2 * Real.pi)
    flowTime b = ENNReal.ofReal T ∧ ScalarPotentialLower b hb T :=
  fibration_scalar_lower g hd hb hq hs hc

example [Nonempty X] (hd : m < n) (hb : IsKahler b) (hq : IsKahler q)
    {s : ℝ} (hs : 0 < s)
    (hc : classOf n X b = s • firstChernClass b hb + classOf n X (holomorphicPull g q)) :
    let T := s / (2 * Real.pi)
    ∃ w, IsForwardMaximal b w (ENNReal.ofReal T) ∧
      Tendsto (flowVol hb w) (𝓝[<] T) (𝓝 0) ∧ singularitySet w T = univ ∧
      ScalarPotentialLower b hb T := by
  rw [← holomorphicPullClass_apply] at hc
  obtain ⟨_,_,_,_,_,_,_,⟨w,hw⟩,hu⟩ := collapse_of_fibration_class g hd hb hq hs hc
  obtain ⟨_,_,_,hl,he⟩ := hu w hw
  exact ⟨w,hw,hl,he,(fibration_scalar_lower g hd hb hq hs hc).2⟩

assert_no_sorry holomorphicPull
#print axioms holomorphicPull
assert_no_sorry holomorphicPull_eval
#print axioms holomorphicPull_eval
assert_no_sorry metricMatrix_holomorphicPull
#print axioms metricMatrix_holomorphicPull
assert_no_sorry holomorphicPull_ddC
#print axioms holomorphicPull_ddC
assert_no_sorry holomorphicPullClass
#print axioms holomorphicPullClass
assert_no_sorry holomorphicPullClass_apply
#print axioms holomorphicPullClass_apply
assert_no_sorry nef_and_zero_of_local_pullback
#print axioms nef_and_zero_of_local_pullback
assert_no_sorry collapse_of_local_pullback
#print axioms collapse_of_local_pullback
assert_no_sorry collapse_of_fibration_class
#print axioms collapse_of_fibration_class
assert_no_sorry bounded_potential_of_holomorphic_pull
#print axioms bounded_potential_of_holomorphic_pull
assert_no_sorry fibration_scalar_lower
#print axioms fibration_scalar_lower

end KAWA
