module

public import ChartCorrection

/-!
# Continuing a zero-initial solution of an autonomous equation

Move the unsolved residual to the origin. It vanishes at the interface.
The new solution therefore has zero initial time derivative and can
be shifted back with its full initial jet. Repeated corrections solve
the equation on the whole unit interval.
-/

public section
namespace KAWA
open Set Filter LeanGeometry
open scoped Topology Manifold ContDiff
set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1700000

local notation "J" => (Icc (0 : ℝ) 1)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
  {α S : ℝ} {w : ℝ → ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "P" => ChartPoints s K
local notation "D" => (potentialDomain s e K U α)
local notation "G" => (chartForcing s e K α)
local notation "H" => (chartPieces s K α)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "π" => (chartPoint (s := s) (K := K) e)


local notation "clip" => (projIcc (0 : ℝ) 1 zero_le_one)
local notation "Z" => (⟨0,by simp⟩ : ↥J)
variable {b : ↥(closedForms n X)}
omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem heat_at_time_zero
    (u : ↥D) (p : P) (ht : p.2.val.1 = 0) :
    chartHeat (fun q ↦ metricMatrix b (e q.1) q.2.val.2) u p = u.val.2.1.val.1 (π p) := by
  have vz : (fun x ↦ potentialValue u (x,p.2.val.1)) = 0 := by
    rw [ht]
    exact funext fun x ↦ (u.property.1 x).1
  have hy : chartLevi (fun x ↦ potentialValue u (x,p.2.val.1)) (e p.1) p.2.val.2 = 0 := by
    rw [vz]
    ext i j
    simp [chartLevi,leviMatrix,leviValue,Function.comp_def]
    rfl
  let A := (metricMatrix b (e p.1) p.2.val.2)⁻¹
  have hx : (A * chartLevi (fun x ↦ potentialValue u (x,p.2.val.1))
      (e p.1) p.2.val.2).trace.re = 0 := by
    rw [hy,Matrix.mul_zero,Matrix.trace_zero,Complex.zero_re]
  exact (congrArg (u.val.2.1.val.1 (π p) - ·) hx).trans (sub_zero _)

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem eval_shift
    (T : ↥D →L[ℝ] ↥G)
    (he : ∀ u (p : P), (T u).val.1 (π p) =
      chartHeat (fun q ↦ metricMatrix b (e q.1) q.2.val.2) u p)
    (a : ↥J) (u v : ↥D)
    (hv : ∀ x (t : ↥J), v.val.1 (x,t) = u.val.1 (x,clip (t.val-a.val)) ∧
      v.val.2.1.val.1 (x,t) = u.val.2.1.val.1 (x,clip (t.val-a.val)))
    (p : P) :
    (T v).val.1 (π p) = (T u).val.1 ((π p).1,clip (p.2.val.1-a.val)) := by
  let t := (π p).2
  let y := clip (t.val-a.val)
  let q : P := ⟨p.1,⟨(y.val,p.2.val.2),y.property,p.2.property.2⟩⟩
  have es : (fun z ↦ potentialValue v (z,p.2.val.1)) =
      (fun z ↦ potentialValue u (z,q.2.val.1)) := by
    funext z
    unfold potentialValue
    rw [projIcc_of_mem _ p.2.property.1,projIcc_of_mem _ q.2.property.1]
    exact (hv z t).1
  let obs (f : X → ℝ) :=
    ((metricMatrix b (e p.1) p.2.val.2)⁻¹ * chartLevi f (e p.1) p.2.val.2).trace.re
  have hc : chartHeat (fun r ↦ metricMatrix b (e r.1) r.2.val.2) v p =
      chartHeat (fun r ↦ metricMatrix b (e r.1) r.2.val.2) u q :=
    congrArg₂ (· - ·) (hv (π p).1 t).2 (congrArg obs es)
  exact (he v p).trans (hc.trans (he u q).symm)

private theorem by_strips {E F R : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (τ : R → ℝ) (ht : ∀ q, τ q ≤ 1)
    (p : R → F →ₗ[ℝ] ℝ) (sep : ∀ f, (∀ q, p q f = 0) → f = 0)
    {δ : ℝ} (hd : 0 < δ)
    (first : ∀ f, ∃ u, ∀ q, τ q ≤ δ → p q (T u) = p q f)
    (step : ∀ a : ↥J, ∀ f, (∀ q, τ q ≤ a.val → p q f = 0) →
      ∃ u, ∀ q, τ q ≤ a.val + δ → p q (T u) = p q f) :
    Function.Surjective T := by
  intro f
  have h (k : ℕ) : ∃ u, ∀ q, τ q ≤ k * δ + δ → p q (T u) = p q f := by
    induction k with
    | zero => simpa using first f
    | succ k ih =>
      obtain ⟨v,hv⟩ := ih
      by_cases h1 : 1 ≤ k * δ + δ
      · exact ⟨v,fun q _ ↦ hv q ((ht q).trans h1)⟩
      let a : ↥J := ⟨k * δ + δ,by positivity,le_of_not_ge h1⟩
      obtain ⟨u,hu⟩ := step a (f - T v) (fun q hq ↦ by
        rw [map_sub,hv q hq,sub_self])
      refine ⟨u+v,fun q hq ↦ ?_⟩
      have hh : τ q ≤ a.val + δ := by
        dsimp [a]
        simpa only [Nat.cast_succ,add_mul,one_mul] using hq
      rw [map_add,map_add,hu q hh,map_sub,sub_add_cancel]
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / δ)
  obtain ⟨u,hu⟩ := h k
  have h1 : 1 ≤ k * δ + δ := ((div_lt_iff₀ hd).mp hk).le.trans (le_add_of_nonneg_right hd.le)
  refine ⟨u,sub_eq_zero.mp (sep _ fun q ↦ ?_)⟩
  rw [map_sub,hu q ((ht q).trans h1),sub_self]

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem moved_forcing {a : ↥J}
    (f g : ↥G) (hg : ∀ x (t : ↥J), g.val.1 (x,t) = f.val.1 (x,clip (t.val + a.val)))
    (hz : ∀ p : P, p.2.val.1 ≤ a.val → f.val.1 (π p) = 0)
    (p : P) :
    g.val.1 ((π p).1,clip (p.2.val.1-a.val)) = f.val.1 (π p) := by
  rw [hg]
  by_cases hle : p.2.val.1 ≤ a.val
  · have he : clip (p.2.val.1-a.val) = Z := projIcc_of_le_left _ (sub_nonpos.mpr hle)
    let q : P := ⟨p.1,⟨(a.val,p.2.val.2),a.property,p.2.property.2⟩⟩
    rw [he,hz p hle]
    dsimp only
    rw [zero_add,projIcc_of_mem _ a.property]
    exact hz q le_rfl
  have hm : p.2.val.1 - a.val ∈ J :=
    ⟨sub_nonneg.mpr (le_of_not_ge hle),(sub_le_self _ a.property.1).trans p.2.property.1.2⟩
  rw [projIcc_of_mem _ hm]
  dsimp only
  rw [sub_add_cancel,projIcc_of_mem _ p.2.property.1]
  rfl

end KAWA
