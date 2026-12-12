module

public import LeanWorkspace.KAWA.VolumeFrame
public import LeanWorkspace.KAWA.VolumeWedge
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-! # From the coordinate wedge coefficients to products in the exterior algebra -/

public section
namespace KAWA
open ExteriorAlgebra Complex Matrix Equiv
open scoped ContDiff Manifold

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Alt" => ExteriorAlgebra ℂ M

private theorem move_generator (x : M) (d : Fin n → M) :
    ι ℂ x * ιMulti ℂ n d = (-1 : ℂ) ^ n • (ιMulti ℂ n d * ι ℂ x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : ι ℂ x * ι ℂ (d 0) = -(ι ℂ (d 0) * ι ℂ x) :=
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R := ℂ) _ _)
    rw [ιMulti_succ_apply, ← mul_assoc, he, neg_mul, mul_assoc, ih, mul_smul_comm,
      pow_succ, mul_smul, neg_one_smul, smul_neg, mul_assoc]

/-- Product of the interleaved coordinate pairs in the exterior algebra. -/
@[expose] noncomputable def exteriorFrame (d b : Fin n → M) : Alt :=
  (List.ofFn fun i ↦ I • (ι ℂ (d i) * ι ℂ (b i))).prod

/-- Reordering the n pairs gives exactly the phase used for the two blocks. -/
theorem exteriorFrame_eq (d b : Fin n → M) :
    exteriorFrame d b = volumePhase n • (ιMulti ℂ n d * ιMulti ℂ n b) := by
  induction n with
  | zero => simp [exteriorFrame, volumePhase]
  | succ n ih =>
    unfold exteriorFrame
    rw [List.ofFn_succ, List.prod_cons]
    change _ * exteriorFrame (vecTail d) (vecTail b) = _
    rw [ih, ιMulti_succ_apply, ιMulti_succ_apply, smul_mul_assoc, mul_smul_comm,
      mul_assoc, ← mul_assoc (ι ℂ (b 0)), move_generator, smul_mul_assoc,
      mul_smul_comm, smul_smul, smul_smul]
    simp only [mul_assoc]
    congr 1
    unfold volumePhase
    rw [Nat.choose_succ_succ, Nat.choose_one_right, pow_add, pow_succ]
    ring

private theorem frame_perm (d b : Fin n → M) (σ τ : Perm (Fin n)) :
    exteriorFrame (d ∘ σ) (b ∘ τ) =
      (((Perm.sign τ : ℤ) : ℂ) * ((Perm.sign σ : ℤ) : ℂ)) • exteriorFrame d b := by
  rw [exteriorFrame_eq, exteriorFrame_eq, AlternatingMap.map_perm, AlternatingMap.map_perm,
    Units.smul_def, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ,
    smul_mul_assoc, mul_smul_comm]
  simp only [smul_smul]
  congr 1
  ring

private theorem restrict_perm (f : (Fin n → Fin n) → Alt)
    (h : ∀ r, ¬Function.Injective r → f r = 0) :
    (∑ r, f r) = ∑ σ : Perm (Fin n), f σ := by
  symm
  refine Fintype.sum_of_injective _ Equiv.coe_fn_injective _ _ ?_ (fun _ ↦ rfl)
  exact fun r hr ↦ h r fun hi ↦ hr ⟨Equiv.ofBijective r
    (Finite.injective_iff_bijective.mp hi), rfl⟩

/-- The coordinate expression i ∑ Gᵢⱼ dzᵢ ∧ dżⱼ in any exterior algebra. -/
@[expose] noncomputable def exterior11 (d b : Fin n → M) (G : Mat) : Alt :=
  ∑ j, ∑ i, G i j • (I • (ι ℂ (d i) * ι ℂ (b j)))

private theorem expand_product (d b : Fin n → M) (G : Fin n → Mat) :
    (List.ofFn fun k ↦ exterior11 d b (G k)).prod =
      ∑ t : Fin n → Fin n, ∑ s : Fin n → Fin n,
        (∏ i, G i (s i) (t i)) • exteriorFrame (d ∘ s) (b ∘ t) := by
  change MultilinearMap.mkPiAlgebraFin ℂ n (ExteriorAlgebra ℂ M)
    (fun k ↦ exterior11 d b (G k)) = _
  unfold exterior11
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MultilinearMap.map_smul_univ]
  rfl

/-- The signed expansion computes a genuine exterior product. -/
theorem exterior_product_eq (d b : Fin n → M) (G : Fin n → Mat) :
    (List.ofFn fun k ↦ exterior11 d b (G k)).prod =
      topWedgeCoeff G • exteriorFrame d b := by
  rw [expand_product, restrict_perm]
  · rw [topWedgeCoeff, Finset.sum_smul]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [restrict_perm, Finset.sum_smul]
    · refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [frame_perm, smul_smul, mul_comm, mul_assoc]
    · intro s hs
      rw [exteriorFrame_eq, ιMulti_eq_zero_of_not_inj (hs.imp Function.Injective.of_comp),
        zero_mul, smul_zero, smul_zero]
  · intro t ht
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [exteriorFrame_eq, ιMulti_eq_zero_of_not_inj (ht.imp Function.Injective.of_comp),
      mul_zero, smul_zero, smul_zero]

private theorem exterior_power (d b : Fin n → M) (G : Mat) :
    exterior11 d b G ^ n = topWedgeCoeff (fun _ ↦ G) • exteriorFrame d b := by
  simpa using exterior_product_eq d b (fun _ ↦ G)

private theorem exterior_mixed (d b : Fin n → M) (hn : 0 < n) (A G : Mat) :
    exterior11 d b A * exterior11 d b G ^ (n - 1) =
      topWedgeCoeff (fun i ↦ if i = ⟨0, hn⟩ then A else G) • exteriorFrame d b := by
  rw [← exterior_product_eq]
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    rw [List.ofFn_succ, List.prod_cons]
    change _ = exterior11 d b (if (0 : Fin (n+1)) = 0 then A else G) *
      (List.ofFn (fun i : Fin n ↦ exterior11 d b (if i.succ = 0 then A else G))).prod
    simp

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {w : ↥(closedForms n X)}

theorem kahlerVolume_exterior (d b : Fin n → M) (hw : IsKahler w) (e : Chart n X)
    {z : Fin n → ℂ} (hz : z ∈ e.val.target) :
    exterior11 d b (metricMatrix w e z)ᵀ ^ n =
      ((kahlerVolume w hw).density e z : ℂ) • exteriorFrame d b := by
  rw [exterior_power, kahlerVolume_density_eq_topWedgeCoeff hw e hz]

theorem wedgeTrace_exterior (d b : Fin n → M) (hn : 0 < n) (hw : IsKahler w)
    {a : RawForm n X} (ha : IsReal11 a) (e : Chart n X)
    {z : Fin n → ℂ} (hz : z ∈ e.val.target) :
    (n : ℂ) • (exterior11 d b (formMatrix a e z)ᵀ * exterior11 d b (metricMatrix w e z)ᵀ ^ (n-1)) =
      (realFormTrace hw ha (e.val.symm z) : ℂ) • (exterior11 d b (metricMatrix w e z)ᵀ ^ n) := by
  rw [exterior_mixed d b hn, exterior_power, smul_smul, smul_smul, wedgeTrace hn hw ha e hz]

end KAWA
