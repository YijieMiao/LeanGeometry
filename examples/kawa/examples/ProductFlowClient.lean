module

import ProductFlow
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.SphereProduct
open Set Filter
open scoped ContDiff Manifold Topology
local notation "P" => OnePoint ℂ
local notation "S" => (OnePoint ℂ × OnePoint ℂ)
local notation "V" => (Fin 2 → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), S; 𝓘(ℝ, ℝ), ℝ⟯
local notation "d(" z "," i ")" => (1 + ‖z i‖ ^ 2)⁻¹ ^ 2
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

local notation "A₀" => classOf 2 S (fsPull 0)
local notation "A₁" => classOf 2 S (fsPull 1)

example (x : H11 2 S) : ∃! p : ℝ × ℝ, x = p.1 • A₀ + p.2 • A₁ := product_coordinates x

example (r s : ℝ) : r • A₀ + s • A₁ ∈ kahlerCone 2 S ↔ 0 < r ∧ 0 < s :=
  product_cone_iff r s

example : ricciForm (fsPull 0 + fsPull 1) prod_kahler = (2 : ℝ) • (fsPull 0 + fsPull 1) :=
  prod_ricci

example (a : ↥(closedForms 2 S)) (ha : IsKahler a) :
    (2 * Real.pi) • firstChernClass a ha = (2 : ℝ) • (A₀ + A₁) ∧
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ classOf 2 S a = r • A₀ + s • A₁ ∧
      let T := min (r/2) (s/2)
      (∀ t : ℝ, classOf 2 S a - (2 * Real.pi * t) • firstChernClass a ha = (r - 2*t) • A₀ + (s - 2*t) • A₁) ∧
      (∀ t : ℝ, classOf 2 S a - (2 * Real.pi * t) • firstChernClass a ha ∈ kahlerCone 2 S ↔ t < T) ∧
      flowTime a = ENNReal.ofReal T ∧
      (r = s → classOf 2 S a - (2 * Real.pi * T) • firstChernClass a ha = 0) ∧
      (r < s → classOf 2 S a - (2 * Real.pi * T) • firstChernClass a ha = (s-r) • A₁) ∧
      (s < r → classOf 2 S a - (2 * Real.pi * T) • firstChernClass a ha = (r-s) • A₀) ∧
      ∃ w, IsForwardMaximal a w (ENNReal.ofReal T) ∧
        (∀ t ∈ Ico 0 T, classOf 2 S (w t) = (r - 2*t) • A₀ + (s - 2*t) • A₁ ∧
          flowVol ha w t = (r - 2*t) * (s - 2*t) * kahlerMetricVolume prod_kahler) ∧
        Tendsto (flowVol ha w) (𝓝[<] T) (𝓝 0) :=
  product_flow a ha

example : flowTime (fsPull 0 + fsPull 1) = ENNReal.ofReal (1/2) := by
  obtain ⟨_,r,s,_,_,h,_,_,ht,_⟩ := product_flow _ prod_kahler
  have h1 : ((1,1) : ℝ × ℝ) = (r,s) :=
    product_class_injective (by simpa only [map_add,one_smul] using h)
  have h2 : r = 1 := (congrArg Prod.fst h1).symm
  have h3 : s = 1 := (congrArg Prod.snd h1).symm
  simpa only [h2,h3,min_self] using ht

assert_no_sorry KAWA.SphereProduct.weighted_trace
#print axioms KAWA.SphereProduct.weighted_trace
assert_no_sorry KAWA.SphereProduct.prod_trace
#print axioms KAWA.SphereProduct.prod_trace
assert_no_sorry KAWA.SphereProduct.firstRatio
#print axioms KAWA.SphereProduct.firstRatio
assert_no_sorry KAWA.SphereProduct.firstRatio_eq
#print axioms KAWA.SphereProduct.firstRatio_eq
assert_no_sorry KAWA.SphereProduct.diag_ratios
#print axioms KAWA.SphereProduct.diag_ratios
assert_no_sorry KAWA.SphereProduct.levi_along
#print axioms KAWA.SphereProduct.levi_along
assert_no_sorry KAWA.SphereProduct.firstRatio_harmonic
#print axioms KAWA.SphereProduct.firstRatio_harmonic
assert_no_sorry KAWA.SphereProduct.firstRatio_constant
#print axioms KAWA.SphereProduct.firstRatio_constant
assert_no_sorry KAWA.SphereProduct.product_constant_trace
#print axioms KAWA.SphereProduct.product_constant_trace
assert_no_sorry KAWA.SphereProduct.product_coordinates
#print axioms KAWA.SphereProduct.product_coordinates
assert_no_sorry KAWA.SphereProduct.productBasis
#print axioms KAWA.SphereProduct.productBasis
assert_no_sorry KAWA.SphereProduct.productBasis_apply
#print axioms KAWA.SphereProduct.productBasis_apply
assert_no_sorry KAWA.SphereProduct.product_chern
#print axioms KAWA.SphereProduct.product_chern
assert_no_sorry KAWA.SphereProduct.product_flow
#print axioms KAWA.SphereProduct.product_flow

end KAWA.SphereProduct
