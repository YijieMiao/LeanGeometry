module

public import SmoothResidual

/-!
# A small scalar solution with a smooth residual at the actual variation
-/

public section
noncomputable section
namespace KAWA
open Set Filter LeanGeometry
open scoped ComplexOrder Matrix.Norms.Elementwise NNReal Topology Manifold ContDiff

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 3000000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
  {α S : ℝ} {w : ℝ → ↥(closedForms n X)}
local notation "J" => (Icc (0 : ℝ) 1)
local notation "V" => (Fin n → ℂ)
local notation "G" => (chartForcing s e K α)
local notation "D" => (potentialDomain s e K U α)
local notation "P" => ChartPoints s K
local notation "π" => (chartPoint (s := s) (K := K) e)

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "T" => (potentialTime (s := s) (e := e) (K := K) (U := U) (α := α))

private theorem image_large {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : E ≃L[ℝ] Y} {F : E → Y} (h : HasStrictFDerivAt F (L : E →L[ℝ] Y) 0)
    {q : E → Prop} (hq : ∀ᶠ x in 𝓝 (0 : E), q x) :
    F '' {x | q x} ∈ 𝓝 (F 0) := by
  rw [← h.map_nhds_eq_of_equiv]
  exact image_mem_map hq

private theorem relative_derivative {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : E ≃L[ℝ] Y) {F : E → Y} (h : HasStrictFDerivAt F (L : E →L[ℝ] Y) 0)
    (hs : ContDiffAt ℝ ∞ F 0) :
    ∀ᶠ x in 𝓝 (0 : E), ∀ z, ‖L.symm (fderiv ℝ F x z) - z‖ ≤ (1/2 : ℝ) * ‖z‖ := by
  let R := fun x ↦ L.symm.toContinuousLinearMap.comp (fderiv ℝ F x) -
    ContinuousLinearMap.id ℝ E
  have hc : ContinuousAt R 0 :=
    (continuousAt_const.clm_comp (hs.continuousAt_fderiv (by simp))).sub continuousAt_const
  have hz : R 0 = 0 := by
    ext v
    simp [R,h.hasFDerivAt.fderiv]
  have ht : ‖R 0‖ < (1 / 2 : ℝ) := by rw [hz,norm_zero]; norm_num
  filter_upwards [hc.norm.eventually (gt_mem_nhds ht)] with u hu z
  exact ((R u).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (le_of_lt hu) (norm_nonneg _))

/-- A single neighborhood of the actual solutions supports the log formula.
Their linearization differs from the trial heat equation by at most one half
after preconditioning by that heat inverse. -/
theorem SmoothMetricFamily.exists_regular_branch
    (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < α) (hl : α < 1)
    {H : X × ℝ → ℝ} (hH : SmoothScalarFamily (n := n) H S) (h0 : ∀ x, H (x,0) = 0) :
    let A := fun q : P ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2
    ∃ (F : ↥D → ↥G) (L : ↥D ≃L[ℝ] ↥G),
      (∀ u (p : P), (L u).val.1 (π p) = chartHeat A u p) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ u : ↥D,
        ContDiffAt ℝ ∞ F u ∧
        (∀ z, ‖L.symm (fderiv ℝ F u z) - z‖ ≤ (1/2 : ℝ) * ‖z‖) ∧
        (∀ᶠ v in 𝓝 u, ∀ p : P, (A p + chartLevi (fun x ↦ potentialValue v (x,p.2.val.1)) (e p.1) p.2.val.2).PosDef ∧
          (F v).val.1 (π p) = (T v).val.1 (π p) -
            Real.log ((A p + chartLevi (fun x ↦ potentialValue v (x,p.2.val.1)) (e p.1) p.2.val.2).det.re / (A p).det.re)) ∧
        (∀ p : X × ↥J, (F u).val.1 p =
          rightTimeShift ε (fun t ↦ H (p.1,t)) p.2 - H (p.1,p.2)) ∧
        ∀ p : P, p.2.val.1 ≤ ε →
          H ((π p).1,p.2.val.1) + (T u).val.1 (π p) =
            Real.log ((A p + chartLevi (fun x ↦ potentialValue u (x,p.2.val.1)) (e p.1) p.2.val.2).det.re / (A p).det.re) := by

  intro A
  have : CompleteSpace ↥D :=
    potentialDomain_complete hc ha (fun i ↦ (hU i).1) (fun i ↦ (hU i).2.1)
  refine (hw.exists_smooth_heat_residual hS hp hU hK hc ha hl).elim fun F hF' ↦
    hF'.elim fun L hL' ↦ ?_
  have hF := hL'.1
  have hD := hL'.2.1
  have hL := hL'.2.2.1
  have hnear := hL'.2.2.2
  refine ⟨F,L,hL,?_⟩
  refine (hH.exists_chartForcing_shift hc hS h0 hK ha hl).elim fun f hf' ↦
    hf'.2.elim fun v hv' ↦ ?_
  have hf := hf'.1
  have hv := hv'.1
  have ht := hv'.2
  have ht' : Tendsto (fun ε ↦ v ε - f) (𝓝[>] 0) (𝓝 (F 0)) := by
    rw [hF, ← sub_self f]
    exact ht.sub tendsto_const_nhds
  have hn := (relative_derivative L hD hnear.self_of_nhds.1).and
    (eventually_eventually_nhds.mpr hnear)
  have hs := image_large (L := L) hD hn
  filter_upwards [ht' hs,self_mem_nhdsWithin] with ε hε hε'
  refine hε.elim fun u hu' ↦ ?_
  have hu := hu'.1.1
  have hn' := hu'.1.2
  have he := hu'.2
  have eq (p : X × ↥J) : (F u).val.1 p =
      rightTimeShift ε (fun t ↦ H (p.1,t)) p.2 - H (p.1,p.2) := by
    exact (congrArg (fun g : ↥G ↦ g.val.1 p) he).trans
      (congrArg₂ (· - ·) (hv ε (le_of_lt hε') p) (hf p))
  refine ⟨u,hn'.self_of_nhds.1,hu,hn'.mono fun _ h ↦ h.2,eq,?_⟩
  intro p h
  have hzero : rightTimeShift ε (fun t ↦ H ((π p).1,t)) (π p).2 = 0 :=
    ite_eq_left h
  have he' := (hn'.self_of_nhds.2 p).2.symm.trans ((eq (π p)).trans
    (congrArg (· - H ((π p).1,p.2.val.1)) hzero))
  exact sub_eq_zero.mp ((add_sub_assoc _ _ _).trans ((congrArg
    (H ((π p).1,p.2.val.1) + ·) he').trans (by rw [zero_sub,add_neg_cancel])))

end KAWA
