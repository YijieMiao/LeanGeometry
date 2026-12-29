module

import KAWAYau

import Mathlib.Util.AssertNoSorry

open KAWA KAWA.Yau KAWA.Mass
open DifferentialGeometry MeasureTheory Set Filter
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Heat.Kernel
open scoped Manifold ContDiff Topology Distributions
set_option maxHeartbeats 2200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
attribute [local instance] realEuclideanModel_manifold realEuclideanModel_finrank_ne_zero

section
variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "Sm" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

example (hp : IsKahler p) (g : Sm) (x : X) (T : ℝ) (hT : 0 < T) :
    2 * (∫ t in Ioc (0 : ℝ) T, ∫ y, heatKernel (realMetric hp) t x y *
      complexLaplacian hp g y ∂μ(hp)) =
      (∫ y, heatKernel (realMetric hp) T x y * g y ∂μ(hp)) - g x :=
  heat_pairing_of_pos hp g x hT

example (hp : IsKahler p) (ν : Measure X) [IsFiniteMeasure ν] (t : ℝ) (ht : 0 < t) :
    ∃ ρ : Sm, (∀ y, ρ y = ∫ x, heatKernel (realMetric hp) t x y ∂ν) ∧
      ∀ g : Sm, (∫ x, ∫ y, heatKernel (realMetric hp) t x y * g y ∂μ(hp) ∂ν) =
        ∫ y, g y * ρ y ∂μ(hp) :=
  heat_density_of_pos hp ν ht

example (hp : IsKahler p) (u : Sm) (A T : ℝ) (hu : ∀ y, -A ≤ complexLaplacian hp u y)
    (hT : 0 < T) (x : X) :
    u x - 2 * A * T ≤ ∫ y, heatKernel (realMetric hp) T x y * u y ∂μ(hp) :=
  smoothed_lower hp u hu hT x

example (hp : IsKahler p) (ν : Measure X) [IsFiniteMeasure ν] :
    ∃ ρ : ℝ → Sm, (∀ t > 0, (∀ x, 0 ≤ ρ t x) ∧ (∫ x, ρ t x ∂μ(hp)) = ν.real univ) ∧
      ∀ g : Sm, Tendsto (fun t ↦ ∫ x, g x * ρ t x ∂μ(hp)) (𝓝[>] 0)
        (𝓝 (∫ x, g x ∂ν)) :=
  heat_approximation hp ν

example (hp : IsKahler p) (u : ℕ → Sm) (C D : ℝ)
    (hb : ∀ i x, |u i x| ≤ C) (hd : ∀ i x, |complexLaplacian hp (u i) x| ≤ D) :
    Equicontinuous (fun i ↦ (u i : X → ℝ)) :=
  equicontinuous_of_trace hp u C D hb hd

variable [ConnectedSpace X]

example (hp : IsKahler p) (ν : Measure X) [IsFiniteMeasure ν] (a : Sm)
    (hm : ν.real univ = ∫ x, a x ∂μ(hp)) :
    ∃ ψ : X → EReal, UpperSemicontinuous ψ ∧ (∀ x, ψ x ≠ ⊤) ∧
      (∀ᵐ x ∂μ(hp), ψ x ≠ ⊥) ∧ Integrable (fun x ↦ (ψ x).toReal) μ(hp) ∧
      ∀ g : Sm, (∫ x, complexLaplacian hp g x * (ψ x).toReal ∂μ(hp)) =
        (∫ x, g x ∂ν) - ∫ x, g x * a x ∂μ(hp) :=
  weak_poisson_ereal hp ν a hm

example (hp : IsKahler p) (A : ℝ) :
    ∃ C : ℝ, ∀ u : Sm, (∀ y, -A ≤ complexLaplacian hp u y) →
      (∀ x, u x ≤ 0) → (∃ x, u x = 0) → (∫ x, |u x| ∂μ(hp)) ≤ C :=
  potential_l1_of_trace_lower hp A

example (hp : IsKahler p) :
    ∃ C : ℝ, ∀ u : Sm, IsKahler (p + ddC n X u) →
      (∀ x, u x ≤ 0) → (∃ x, u x = 0) → (∫ x, |u x| ∂μ(hp)) ≤ C :=
  potential_l1 hp

example (hp : IsKahler p) (D : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : Sm, (∀ x, 0 ≤ w x) → (∃ x, w x = 1) →
      (∀ x, -D ≤ complexLaplacian hp w x) → c ≤ ∫ x, w x ∂μ(hp) :=
  maximum_mass hp D

example (hp : IsKahler p) (t : ℝ) (hr : HasLocalRealization hp α t) :
    ∃ ψ : X → WithBot ℝ, RepresentsCurrent hp α t ψ :=
  global_of_local hp hr

example (hp : IsKahler p) (ha : IsNef n X (classOf n X α)) :
    ∃ ψ : X → WithBot ℝ, RepresentsCurrent hp α 0 ψ :=
  nef_potential hp ha

example (hp : IsKahler p) (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (hy : ∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (F : Sm),
      (∫ x, (Real.exp (F x) - 1) ∂μ(hb)) = 0 →
      ∃! u : Sm, sSup (Set.range ⇑u) = 0 ∧ IsKahler (b + ddC n X u) ∧
        ∀ x, relativeDet hb (b + ddC n X u) x = Real.exp (F x)) :
    let M := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let t := topPowerIntegral hp α / ((n : ℝ) * M)
    0 < M ∧ 0 < t ∧ ∃ ψ : X → WithBot ℝ, RepresentsCurrent hp α t ψ :=
  ratio_potential hp ha hv ((prescribed_iff_normalized hp).mpr hy)

example (hp : IsKahler p) (F : Sm) :
    ∃ O : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : ℝ, 0 < k → ∀ (u : Sm) (q : ↥(closedForms n X)),
      IsKahler q → q = p + ddC n X u →
      (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
      ∀ x y, u x - u y ≤ O :=
  path_oscillation hp F

example (hp : IsKahler p) (F : Sm) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : ℝ, 0 < k → ∀ (u : Sm) (q : ↥(closedForms n X)),
      ∀ hq : IsKahler q, q = p + ddC n X u →
      (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
      (∀ x, metricTrace hp q x ≤ C ∧ metricTrace hq p x ≤ C) ∧
      ∀ (e : Chart n X) (z : V), z ∈ e.val.target → ∀ v : V,
        q.val e z ![v,Complex.I • v] ≤ C * p.val e z ![v,Complex.I • v] ∧
        p.val e z ![v,Complex.I • v] ≤ C * q.val e z ![v,Complex.I • v] :=
  path_equivalence hp F

example (hp : IsKahler p) (F : Sm) (x₀ : X) (s k : ℕ → ℝ) (u : ℕ → Sm)
    (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) (hk : ∀ i, 0 < k i)
    (hu : ∀ i, u i x₀ = 0) (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = k i * Real.exp (s i * F x)) :
    ∃ (f : X → ℝ) (φ : ℕ → ℕ), Continuous f ∧ StrictMono φ ∧ f x₀ = 0 ∧
      TendstoUniformly (fun i ↦ ⇑(u (φ i))) f atTop :=
  path_subsequence hp F x₀ s k u hs hk hu hq he

example (hp : IsKahler p) (ν : Measure X) [IsFiniteMeasure ν] (a : Sm)
    (hm : ν.real univ = ∫ x, a x ∂μ(hp)) {u : X → ℝ} (hi : Integrable u μ(hp))
    (h : ∀ g : Sm, (∫ x, complexLaplacian hp g x * u x ∂μ(hp)) =
      (∫ x, g x ∂ν) - ∫ x, g x * a x ∂μ(hp)) :
    ∃ v : ℝ → Sm, (∀ t > 0, (∫ x, v t x ∂μ(hp)) = ∫ x, u x ∂μ(hp)) ∧
      (∀ t > 0, ∀ x, 0 ≤ a x + complexLaplacian hp (v t) x) ∧
      ∀ g : Sm, Tendsto (fun t ↦ ∫ x, g x * v t x ∂μ(hp)) (𝓝[>] 0)
        (𝓝 (∫ x, g x * u x ∂μ(hp))) :=
  smooth_approximation hp ν a hm hi h

example (hp : IsKahler p) (ha : IsNef n X (classOf n X α)) :
    ∃ (ψ : X → WithBot ℝ) (v : ℝ → Sm)
      (T : ∀ a : X, LocalRegularization.PositiveCurrent (domain (achart V a)) (imag n)),
      RepresentsCurrent hp α 0 ψ ∧
      (∀ s > 0, classOf n X (α + ddC n X (v s)) = classOf n X α) ∧
      (∀ s > 0, ∀ x, 0 ≤ metricTrace hp (α + ddC n X (v s)) x) ∧
      (∀ s > 0, (∫ x, v s x ∂μ(hp)) = ∫ x, (ψ x).unbotD 0 ∂μ(hp)) ∧
      (∀ g : Sm, Tendsto (fun s ↦ ∫ x, g x * v s x ∂μ(hp)) (𝓝[>] 0)
        (𝓝 (∫ x, g x * (ψ x).unbotD 0 ∂μ(hp)))) ∧
      (∀ x, (T x).IsClosed) ∧
      (∀ (x : X) (φ : 𝓓(domain (achart V x), ℝ)) (a b : V),
        (T x).act φ ![a,b] = (∫ z, φ z * α.val (achart V x) z ![a,b] ∂coordHaar n) +
          ∫ y, pushTest hp (achart V x) (leviTest φ a b) y * (ψ y).unbotD 0 ∂μ(hp)) ∧
      ∀ (x : X) (φ : 𝓓(domain (achart V x), ℝ)) (a b : V),
        Tendsto (fun s ↦ ∫ z, φ z * (α + ddC n X (v s)).val (achart V x) z ![a,b] ∂coordHaar n)
          (𝓝[>] 0) (𝓝 ((T x).act φ ![a,b])) := by
  obtain ⟨ψ,hr⟩ := nef_potential hp ha
  obtain ⟨v,T,hc,ht,hm,hw,hcl,hcoeff,_,hlim⟩ := hr.smooth_approximation
  exact ⟨ψ,v,T,hr,hc,ht,hm,hw,hcl,hcoeff,hlim⟩
end

section
variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (Fin 1 → ℂ) Z]
    [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
    {b a : ↥(closedForms 1 Z)}

example (hb : IsKahler b) (ha : IsNef 1 Z (classOf 1 Z a)) (hv : 0 < topPowerIntegral hb a) :
    let M := mixedPowerIntegral hb a (Finset.univ.erase (0 : Fin 1))
    let t := topPowerIntegral hb a / ((1 : ℝ) * M)
    0 < M ∧ 0 < t ∧ ∃ ψ : Z → WithBot ℝ, RepresentsCurrent hb a t ψ :=
  curve_ratio_potential hb ha hv
end
assert_no_sorry KAWA.Yau.heat_pairing_of_pos
#print axioms KAWA.Yau.heat_pairing_of_pos
assert_no_sorry KAWA.Yau.heat_pairing
#print axioms KAWA.Yau.heat_pairing
assert_no_sorry KAWA.Yau.heat_density_of_pos
#print axioms KAWA.Yau.heat_density_of_pos
assert_no_sorry KAWA.Yau.heat_density
#print axioms KAWA.Yau.heat_density
assert_no_sorry KAWA.Yau.smoothed_lower
#print axioms KAWA.Yau.smoothed_lower
assert_no_sorry KAWA.Yau.potential_l1_of_trace_lower
#print axioms KAWA.Yau.potential_l1_of_trace_lower
assert_no_sorry KAWA.Yau.potential_l1
#print axioms KAWA.Yau.potential_l1
assert_no_sorry KAWA.Yau.maximum_mass
#print axioms KAWA.Yau.maximum_mass
assert_no_sorry KAWA.Yau.heat_approximation
#print axioms KAWA.Yau.heat_approximation
assert_no_sorry KAWA.Yau.weak_poisson_ereal
#print axioms KAWA.Yau.weak_poisson_ereal
assert_no_sorry KAWA.Yau.weak_poisson
#print axioms KAWA.Yau.weak_poisson
assert_no_sorry KAWA.Yau.global_of_local
#print axioms KAWA.Yau.global_of_local
assert_no_sorry KAWA.Yau.nef_potential
#print axioms KAWA.Yau.nef_potential
assert_no_sorry KAWA.Yau.ratio_potential
#print axioms KAWA.Yau.ratio_potential
assert_no_sorry KAWA.Yau.curve_ratio_potential
#print axioms KAWA.Yau.curve_ratio_potential
assert_no_sorry KAWA.Yau.path_oscillation
#print axioms KAWA.Yau.path_oscillation
assert_no_sorry KAWA.Yau.path_equivalence
#print axioms KAWA.Yau.path_equivalence
assert_no_sorry KAWA.Yau.smooth_approximation
#print axioms KAWA.Yau.smooth_approximation
assert_no_sorry KAWA.Yau.RepresentsCurrent.smooth_approximation
#print axioms KAWA.Yau.RepresentsCurrent.smooth_approximation
assert_no_sorry KAWA.Yau.equicontinuous_of_trace
#print axioms KAWA.Yau.equicontinuous_of_trace
assert_no_sorry KAWA.Yau.path_subsequence
#print axioms KAWA.Yau.path_subsequence
assert_no_sorry KAWA.Yau.upper_at_smooth_germ
#print axioms KAWA.Yau.upper_at_smooth_germ
assert_no_sorry KAWA.Yau.RepresentsCurrent.upper_of_germ
#print axioms KAWA.Yau.RepresentsCurrent.upper_of_germ
assert_no_sorry KAWA.Yau.RepresentsCurrent.upper_of_log
#print axioms KAWA.Yau.RepresentsCurrent.upper_of_log
assert_no_sorry KAWA.Yau.solve_with_mass
#print axioms KAWA.Yau.solve_with_mass
assert_no_sorry KAWA.Yau.test_decomposition
#print axioms KAWA.Yau.test_decomposition
assert_no_sorry KAWA.Yau.weak_convergence
#print axioms KAWA.Yau.weak_convergence
assert_no_sorry KAWA.Yau.approximate_from_densities
#print axioms KAWA.Yau.approximate_from_densities
assert_no_sorry KAWA.Yau.mixed_convergence
#print axioms KAWA.Yau.mixed_convergence
assert_no_sorry KAWA.Yau.equicontinuous_of_kernel
#print axioms KAWA.Yau.equicontinuous_of_kernel
assert_no_sorry KAWA.Yau.subseq_of_equicontinuous
#print axioms KAWA.Yau.subseq_of_equicontinuous
