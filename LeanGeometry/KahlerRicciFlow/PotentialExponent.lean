module

public import LeanGeometry.KahlerRicciFlow.PotentialDomain
import all LeanGeometry.KahlerRicciFlow.PotentialDomain
import LeanGeometry.Analysis.PDE.HolderLimit
import Mathlib.Tactic.NormNum

/-!
# Changing exponent in the zero-initial potential domain

For the linear problem preceding KAWA Theorem 3.5, a uniformly bounded
sequence at exponent α that converges in the weaker graph at α/2 has a
limit at exponent α. Only pointwise convergence of the weighted fields'
values is needed to restore their stronger bounds. The spatial derivatives
and initial condition are taken from the same weaker limit.
-/

public section
namespace KAWA
open Filter Set LeanGeometry
open scoped Topology
noncomputable section

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1500000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {α β : ℝ}

local notation "D(" a ")" => (potentialDomain s e K U a)
local notation "G(" a ")" => (chartForcing s e K a)
local notation "H(" a ")" => (chartPieces s K a)
local notation "B(" u ")" => (Prod.snd (Prod.snd (Prod.snd (Prod.snd (Subtype.val u)))))

private theorem repack (u : ↥D(α)) (w : ↥G(β))
    (hw : ∀ p, w.val.1 p = u.val.2.1.val.1 p)
    (r m : Fin n → Fin n → ↥H(β))
    (hr : ∀ i j p, (r i j).val.1 p = (B(u) i j).1.val.1 p)
    (hm : ∀ i j p, (m i j).val.1 p = (B(u) i j).2.val.1 p) :
    ∃ v : ↥D(β), v.val.1 = u.val.1 ∧
      (∀ p, v.val.2.1.val.1 p = u.val.2.1.val.1 p) ∧ v.val.2.2.2.1 = u.val.2.2.2.1 := by
  let q : PotentialData s e K U β :=
    (u.val.1, w, u.val.2.2.1, u.val.2.2.2.1, fun i j ↦ (r i j, m i j))
  -- Use id_eq to reduce each jet projection against the identity. Comparing
  -- nested projections at different exponents directly is costly in kernel replay.
  have hval : q.1 = u.val.1 := rfl
  have hfirst : q.2.2.1 = u.val.2.2.1 := id_eq _
  have hsecond : q.2.2.2.1 = u.val.2.2.2.1 := id_eq _
  have h : q ∈ D(β) := by
    refine ⟨fun x ↦ ⟨(u.property.1 x).1, fun t ↦ ?_⟩, ?_, fun p i j ↦ ?_⟩
    · dsimp only [q]
      rw [hw]
      exact (u.property.1 x).2 t
    · intro i t z hz
      rw [hfirst, hsecond]
      exact u.property.2.1 i t z hz
    · rw [hsecond]
      exact ⟨(hr i j p).trans (u.property.2.2 p i j).1,
        (hm i j p).trans (u.property.2.2 p i j).2⟩
  exact ⟨⟨q, h⟩, hval, hw, hsecond⟩

private theorem half_power (r t α : ℝ) :
    (r ^ 2 + |t|) ^ (α / 2) = ((r ^ 2 + |t|) ^ (α / 2 / 2)) ^ 2 := by
  have h : 0 ≤ r ^ 2 + |t| := by positivity
  rw [← Real.rpow_natCast ((r ^ 2 + |t|) ^ (α / 2 / 2)) 2, ← Real.rpow_mul h]
  norm_num

/-- Lower the exponent of all weighted fields while preserving the values,
the time derivative and the full second jet. -/
theorem potential_half (u : ↥D(α)) :
    ∃ v : ↥D(α / 2), v.val.1 = u.val.1 ∧
      (∀ p, v.val.2.1.val.1 p = u.val.2.1.val.1 p) ∧ v.val.2.2.2.1 = u.val.2.2.2.1 := by
  have time : ∃ w : ↥G(α / 2), ∀ p, w.val.1 p = u.val.2.1.val.1 p := by
    unfold chartForcing
    refine holderGraph.exists_half ?_ u.val.2.1
    exact fun _ ↦ half_power _ _ _
  have piece (x : ↥H(α)) : ∃ y : ↥H(α / 2), ∀ p, y.val.1 p = x.val.1 p := by
    unfold chartPieces
    refine holderGraph.exists_half ?_ x
    exact fun _ ↦ half_power _ _ _
  obtain ⟨w, hw⟩ := time
  choose r hr using fun i j ↦ piece (B(u) i j).1
  choose m hm using fun i j ↦ piece (B(u) i j).2
  exact repack u w hw r m hr hm

private theorem recover_graph {P Q : Type*} {a b : Q → P} {d w : Q → ℝ}
    (u : ℕ → ↥(holderGraph a b d)) {C : ℝ} (hu : ∀ j, ‖u j‖ ≤ C)
    (v : ℕ → ↥(holderGraph a b w)) (hv : ∀ j p, (v j).val.1 p = (u j).val.1 p)
    {g : ↥(holderGraph a b w)} (hg : Tendsto v atTop (𝓝 g)) :
    ∃ f : ↥(holderGraph a b d), ∀ p, f.val.1 p = g.val.1 p :=
  holderGraph.exists_of_pointwise u hu _ fun p ↦ (graph_lim hg p).congr (fun j ↦ hv j p)

private theorem same_levi {u : ↥D(α)} {v : ↥D(β)}
    (hv : v.val.2.2.2.1 = u.val.2.2.2.1) (i j : Fin n) (p : ChartPoints s K) :
    (B(v) i j).1.val.1 p = (B(u) i j).1.val.1 p ∧
      (B(v) i j).2.val.1 p = (B(u) i j).2.val.1 p := by
  have hu := u.property.2.2 p i j
  have h := v.property.2.2 p i j
  dsimp only at hu h
  rw [hv] at h
  exact ⟨h.1.trans hu.1.symm,h.2.trans hu.2.symm⟩

private theorem time_bound (u : ↥D(α)) :
    ‖u.val.2.1‖ ≤ ‖u‖ :=
  (norm_fst_le u.val.2).trans (norm_snd_le u.val)

private theorem entry_bound (u : ↥D(α)) (i j : Fin n) :
    ‖B(u) i j‖ ≤ ‖u‖ :=
  (norm_le_pi_norm (B(u) i) j).trans ((norm_le_pi_norm B(u) i).trans
    ((norm_snd_le u.val.2.2.2).trans ((norm_snd_le u.val.2.2).trans
      ((norm_snd_le u.val.2).trans (norm_snd_le u.val)))))

/-- A uniformly bounded sequence of zero-initial potentials that converges
at half exponent has limit values and time derivative realized at full
exponent. No convergence at full exponent is asserted. -/
theorem potential_upgrade (u : ℕ → ↥D(α)) {C : ℝ} (hu : ∀ j, ‖u j‖ ≤ C)
    (v : ℕ → ↥D(α / 2))
    (hv : ∀ j, (v j).val.1 = (u j).val.1 ∧
      (∀ p, (v j).val.2.1.val.1 p = (u j).val.2.1.val.1 p) ∧
      (v j).val.2.2.2.1 = (u j).val.2.2.2.1)
    {g : ↥D(α / 2)} (hg : Tendsto v atTop (𝓝 g)) :
    ∃ f : ↥D(α), f.val.1 = g.val.1 ∧
      ∀ p, f.val.2.1.val.1 p = g.val.2.1.val.1 p := by
  have h := continuousAt_subtype_val.tendsto.comp hg
  have htime := h.snd_nhds.fst_nhds
  have hlevi := h.snd_nhds.snd_nhds.snd_nhds.snd_nhds
  have ht : ∃ w : ↥G(α), ∀ p, w.val.1 p = g.val.2.1.val.1 p := by
    unfold chartForcing
    exact recover_graph (fun l ↦ (u l).val.2.1) (fun l ↦ (time_bound (u l)).trans (hu l))
      (fun l ↦ (v l).val.2.1) (fun l ↦ (hv l).2.1) htime
  have he (i j : Fin n) :
      (∃ r : ↥H(α), ∀ p, r.val.1 p = (B(g) i j).1.val.1 p) ∧
      (∃ m : ↥H(α), ∀ p, m.val.1 p = (B(g) i j).2.val.1 p) := by
    have hp := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlevi i) j
    have hn (l : ℕ) := (entry_bound (u l) i j).trans (hu l)
    have ha (l : ℕ) := same_levi (u := u l) (v := v l) (hv l).2.2 i j
    unfold chartPieces
    exact ⟨recover_graph (fun l ↦ (B(u l) i j).1)
      (fun l ↦ (norm_fst_le _).trans (hn l)) (fun l ↦ (B(v l) i j).1)
      (fun l p ↦ (ha l p).1) hp.fst_nhds,
      recover_graph (fun l ↦ (B(u l) i j).2)
        (fun l ↦ (norm_snd_le _).trans (hn l)) (fun l ↦ (B(v l) i j).2)
        (fun l p ↦ (ha l p).2) hp.snd_nhds⟩
  obtain ⟨w,hw⟩ := ht
  choose r hr using fun i j ↦ (he i j).1
  choose m hm using fun i j ↦ (he i j).2
  obtain ⟨f,hf,hd,_⟩ := repack g w hw r m hr hm
  exact ⟨f,hf,hd⟩

end
end KAWA
