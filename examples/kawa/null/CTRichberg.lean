module

public import CTUpperTest
public import CTPatchMax

/-! # Finite Richberg gluing near a closed subset, in the upper-test formulation

Collins–Tosatti, §3, pp. 15–16. Simultaneous gluing avoids a recursive
loss of the lower bound. A branch is unpenalized on its closed core.
-/

public section
noncomputable section
namespace KAWA.CT
open Set Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ} {a : H11 n X}
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open scoped MatrixOrder ComplexOrder
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

variable {ι : Type*} [Fintype ι] {V : Set X} {t : X → WithBot ℝ}
  {W K : ι → Set X} {φ : ι → X → WithBot ℝ} {c : ℝ}

/-- Construct the neighbourhood and potential with one strict bound, exact
trace and a continuous difference to every incident model, including poles. -/
theorem richberg (hb : IsKahler b) (hc : 0 < c)
    (hopen : ∀ i, IsOpen (W i)) (hclosed : ∀ i, IsClosed (K i))
    (hsub : ∀ i, K i ⊆ W i) (hcover : ∀ x ∈ V, ∃ i, x ∈ K i)
    (hdense : V ⊆ closure {x | x ∈ V ∧ t x ≠ ⊥})
    (hres : ∀ i, EqOn (φ i) t (V ∩ W i))
    (hdiff : ∀ i j, ∀ x ∈ W i ∩ W j, DiffAt (φ i) (φ j) x)
    (hcont : ∀ i, ContinuousOn (φ i) (W i))
    (hlev : ∀ i, ∀ x ∈ W i, UpperLeviAt b p (2*c) (φ i) x) :
    ∃ (D : Set X) (u : X → WithBot ℝ), IsOpen D ∧ V ⊆ D ∧ D ⊆ ⋃ i, W i ∧
      EqOn u t V ∧ ContinuousOn u D ∧
      (∀ i, ∀ x ∈ D ∩ W i, DiffAt u (φ i) x ∧ (u x = ⊥ ↔ φ i x = ⊥)) ∧
      ∀ x ∈ D, UpperLeviAt b p c u x := by
  classical
  choose U ho hku huw using fun i ↦
    normal_exists_closure_subset (hclosed i) (hopen i) (hsub i)
  choose g hg hg0 hneg hk using fun i ↦ richberg_cutoff hb hc (hclosed i) (ho i) (hku i)
  let f : ι → X → WithBot ℝ := fun i y ↦ φ i y + ↑(g i y)
  let u := patchMax U f
  have hw (i : ι) : U i ⊆ W i := subset_closure.trans (huw i)
  have hgc (i : ι) : Continuous (g i) := (g i).contMDiff.continuous
  have hfu (x : X) (hx : x ∈ V) : u x = t x := by
    obtain ⟨j,hj⟩ := hcover x hx
    apply le_antisymm
    · refine Finset.sup_le_iff.mpr ?_
      intro i hi
      have hi' : x ∈ U i := (Finset.mem_filter.mp hi).2
      change φ i x + ↑(g i x) ≤ t x
      rw [hres i ⟨hx,hw i hi'⟩]
      exact add_le_of_nonpos_right (WithBot.coe_le_coe.mpr (hg i x))
    · have hj' := le_patchMax (f := f) (U := U) (hku j hj)
      simpa only [f,hres j ⟨hx,hsub j hj⟩,hg0 j x hj,WithBot.coe_zero,add_zero] using hj'
  have hlev' (x : X) (i : ι) (hi : x ∈ U i) : UpperLeviAt b p c u x := by
    obtain ⟨j,hj,he,hle⟩ := patchMax_active (f := f) ho hi
    exact ((hlev j x (hw j hj)).shift (g j) (hk j)).envelope he hle
  let G := {y | (∃ i, y ∈ U i) ∧ ∀ i, y ∈ W i → DiffAt u (φ i) y}
  have hV : V ⊆ interior G := by
    intro x hx
    obtain ⟨j,hj⟩ := hcover x hx
    have hd (i : ι) (hix : x ∈ closure (U i)) (hni : x ∉ U i) :
        ∀ᶠ y in 𝓝 x, f i y ≤ f j y := by
      have hi := huw i hix
      have hj' := hsub j hj
      apply (hdiff i j x ⟨hi,hj'⟩).boundary _ (hgc i).continuousAt (hgc j).continuousAt
      · rw [hg0 j x hj]
        exact hneg i x hni
      · have hfreq := mem_closure_iff_frequently.mp (hdense hx)
        refine (hfreq.and_eventually (((hopen i).eventually_mem hi).and
          ((hopen j).eventually_mem hj'))).mono ?_
        rintro y ⟨⟨hy,hne⟩,hy₁,hy₂⟩
        rw [hres i ⟨hy,hy₁⟩,hres j ⟨hy,hy₂⟩]
        exact ⟨rfl,hne⟩
    obtain ⟨s,hjs,hs⟩ := patchMax_local ho (hku j hj) hd
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hs,hs.eventually_nhds] with y hy hyn
    refine ⟨⟨j,hy.1 j hjs⟩,?_⟩
    intro k hk'
    apply diffAt_patchMax ⟨j,hjs⟩ (hyn.mono fun _ h ↦ h.2)
    intro i hi
    exact (hdiff i k y ⟨hw i (hy.1 i hi),hk'⟩).shift
      (.of_forall fun _ ↦ (hgc i).continuousAt)
  refine ⟨interior G,u,isOpen_interior,hV,?_,hfu,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := (show x ∈ G from interior_subset hx).1
    exact mem_iUnion.mpr ⟨i,hw i hi⟩
  · intro x hx
    have hx' : x ∈ G := interior_subset hx
    obtain ⟨i,hi⟩ := hx'.1
    have hci := (hcont i).continuousAt ((hopen i).mem_nhds (hw i hi))
    exact ((hx'.2 i (hw i hi)).continuousAt hci).continuousWithinAt
  · intro i x hx
    have hh := (show x ∈ G from interior_subset hx.1).2 i hx.2
    exact ⟨hh,hh.poles⟩
  · intro x hx
    obtain ⟨i,hi⟩ := (show x ∈ G from interior_subset hx).1
    exact hlev' x i hi

end KAWA.CT
