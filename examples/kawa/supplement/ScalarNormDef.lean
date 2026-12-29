module

public import MixedContraction
import LeanGeometry.Geometry.Kahler.GlobalPotential

/-!
# Mixed covariant scalar norms

Tosatti, KAWA notes v5, §2.3, p. 8. Scalars are rank zero tensors. The
covariant derivative adds each new slot at the front. Restrict the first
p slots to type (1,0) and the last q to type (0,1). The background
connection preserves both types by `RealChart.christoffel_chartJ`.
-/

public section
noncomputable section
namespace KAWA
open Set RealChart
open scoped Manifold ContDiff

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- A smooth function as a rank zero tensor in one chart. -/
@[expose] def scalarTensor (f : FunR) (e : Chart n X) : V → V [×0]→L[ℝ] ℝ :=
  (continuousMultilinearCurryFin0 ℝ V ℝ).symm ∘ (f ∘ e.val.symm)

/-- The order of the derivative slots in §2.3, outermost first. -/
@[expose] def scalarSlots (p q : ℕ) (i : Fin (0 + (p+q))) : Bool :=
  decide (i.val < p)

/-- Pointwise Hilbert norm of the indicated mixed derivative in a chart. -/
@[expose] def scalarMixedAt (b : ↥(closedForms n X)) (f : FunR) (p q : ℕ)
    (e : Chart n X) (z : V) : ℝ :=
  mixedNorm (chartMetric b e z) (chartJ n) (scalarSlots p q)
    (covariantJet (christoffel (chartMetric b e)) (scalarTensor f e) (p+q) z)

/-- Pointwise mixed covariant norm at a point of the manifold. -/
@[expose] def scalarMixedSize (b : ↥(closedForms n X)) (f : FunR) (p q : ℕ) (x : X) : ℝ :=
  scalarMixedAt b f p q ⟨chartAt V x,chart_mem_atlas _ _⟩ (chartAt V x x)

/-- The scalar Cᵏ norm on a compact manifold from Tosatti §2.3. For
each pair p ≤ q with p+q ≤ k, take the supremum before summing. -/
@[expose] def scalarCKNorm (b : ↥(closedForms n X)) (f : FunR) (k : ℕ) : ℝ :=
  ∑ i ∈ OpenDomain.mixedOrders k, sSup (range (scalarMixedSize b f i.1 i.2))

omit [T2Space X] [CompactSpace X] in
theorem scalarTensor_smooth (f : FunR) (e : Chart n X) :
    ContDiffOn ℝ ∞ (scalarTensor f e) e.val.target := by
  exact (continuousMultilinearCurryFin0 ℝ V ℝ).symm.contDiff.comp_contDiffOn
    (fun _ hz ↦ (smooth_in_chart f e hz).contDiffWithinAt)

theorem scalarMixedSize_eq (hb : IsKahler b) (f : FunR) (p q : ℕ)
    (e : Chart n X) {x : X} (he : x ∈ e.val.source) :
    scalarMixedSize b f p q x = scalarMixedAt b f p q e (e.val x) := by
  let a : Chart n X := ⟨chartAt V x,chart_mem_atlas _ _⟩
  have ha : x ∈ a.val.source := mem_chart_source _ _
  have h := chart_covariantJet_change b isOpen_univ (fun i z hz _ ↦ hb i z hz) a e
    (T := scalarTensor f a) (scalarTensor_smooth f e)
    (fun z _ hz _ ↦ by simp only [scalarTensor,Function.comp_apply,
      continuousMultilinearCurryFin0_symm_apply_apply,e.val.left_inv hz])
    (mem_univ x) ha he (p+q)
  exact chart_mixedNorm_change b a e ha he (fun i hi ↦ hb i _ (i.val.map_source hi))
    h.1 (scalarSlots p q)

/-- The coordinate contraction above (2.3), including rank zero. -/
theorem scalarMixedSize_sq_eq_contraction (hb : IsKahler b) (f : FunR) (p q : ℕ)
    (e : Chart n X) {x : X} (he : x ∈ e.val.source) :
    ((scalarMixedSize b f p q x ^ 2 : ℝ) : ℂ) =
      hermitianContraction (metricMatrix b e (e.val x)) (scalarSlots p q)
        (coordinateComponent (scalarSlots p q)
          (covariantJet (christoffel (chartMetric b e)) (scalarTensor f e) (p+q) (e.val x))) := by
  rw [scalarMixedSize_eq hb f p q e he]
  have hz := e.val.map_source he
  exact mixedNorm_sq_eq_contraction b e hz
    (fun v hv ↦ by rw [chartMetric_apply b e hz]; exact hb e _ hz v hv) _ _

end KAWA
