module

import BiholoRicci
import FubiniStudy
import CurveShrink
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA
open Set Filter Matrix
open scoped ContDiff Topology Manifold
local notation "V(" m ")" => (Fin m → ℂ)
local notation "J(" m ")" => 𝓘(ℂ,V(m))
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {n : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace V(n) M] [IsManifold J(n) ω M]
  [TopologicalSpace N] [ChartedSpace V(n) N] [IsManifold J(n) ω N]
  (g : Diffeomorph J(n) J(n) M N ω)

assert_no_sorry KAWA.biholo_coordinate_smooth
assert_no_sorry KAWA.biholo_coordinate_near
assert_no_sorry KAWA.biholo_coordinate_left
assert_no_sorry KAWA.biholo_coordinate_injective
assert_no_sorry KAWA.biholo_target_change
assert_no_sorry KAWA.biholo_source_change
assert_no_sorry KAWA.biholoPull_eval
assert_no_sorry KAWA.biholoPull_smul
assert_no_sorry KAWA.metricMatrix_biholoPull
assert_no_sorry KAWA.biholoPull_kahler
assert_no_sorry KAWA.metricMatrix_det_biholoPull
assert_no_sorry KAWA.biholoPull_ricci
assert_no_sorry KAWA.biholoPull_einstein
assert_no_sorry KAWA.biholoPull

example (b : ↥(closedForms n N)) (e : Chart n M) (f : Chart n N)
    {z : V(n)} (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source) (u v : V(n)) :
    (biholoPull g b).val e z ![u,v] = b.val f (f.val (g (e.val.symm z)))
      ![fderiv ℂ (f.val ∘ g ∘ e.val.symm) z u,fderiv ℂ (f.val ∘ g ∘ e.val.symm) z v] :=
  biholoPull_eval g b e f hz hx u v

example (b : ↥(closedForms n N)) (e : Chart n M) (f : Chart n N)
    {z : V(n)} (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source) :
    (metricMatrix (biholoPull g b) e z).det.re =
      Complex.normSq (LinearMap.toMatrix' (fderiv ℂ (f.val ∘ g ∘ e.val.symm) z).toLinearMap).det *
        (metricMatrix b f (f.val (g (e.val.symm z)))).det.re :=
  metricMatrix_det_biholoPull g b e f hz hx

example [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
    (b : ↥(closedForms n N)) (hb : IsKahler b) :
    ricciForm (biholoPull g b) (biholoPull_kahler g hb) = biholoPull g (ricciForm b hb) :=
  biholoPull_ricci g hb

example {X : Type*} [TopologicalSpace X] [ChartedSpace V(1) X] [IsManifold J(1) ω X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X]
    (e : Diffeomorph J(1) J(1) X (OnePoint ℂ) ω)
    (a : ↥(closedForms 1 X)) (ha : IsKahler a) :
    ∃ r : ℝ, 0 < r ∧ classOf 1 X a = r • classOf 1 X (biholoPull e Sphere.fubiniStudy) ∧
      flowTime a = ENNReal.ofReal (r / 2) := by
  have hb := biholoPull_kahler e Sphere.fubiniStudy_kahler
  have he := biholoPull_einstein e Sphere.fubiniStudy_kahler Sphere.fubiniStudy_ricci
  obtain ⟨r,hr,h⟩ := curve_kahler_class hb ha
  exact ⟨r,hr,h,(positive_curve_extinction hb he ha hr h).1⟩

end KAWA
