module

public import QValuedFunctionsRevisited.WeakPartial
import Mathlib.Topology.Order.IsLUB

/-! # Existence of the intrinsic Dirichlet energy

De Lellis–Spadaro, after Definition 0.5: each coordinate admits a least
almost-everywhere upper bound. We minimize the integral of admissible
majorants, take the pointwise infimum of a countable minimizing sequence,
and compare with the minimum of any two majorants. The exceptional set may
depend on the distance probe.
-/

public section
noncomputable section
namespace BoundaryMinimizers
open MeasureTheory Filter Set
open scoped ENNReal Topology

private def Majorant {X I : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ≥0∞)
    (F : I → X → ℝ) (b : X → ℝ) : Prop :=
  MemLp b p μ ∧ 0 ≤ᵐ[μ] b ∧ ∀ i, F i ≤ᵐ[μ] b

private theorem exists_least_majorant {X I : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p) {F : I → X → ℝ}
    (hex : ∃ b, Majorant μ p F b) :
    ∃ b, Majorant μ p F b ∧ ∀ c, Majorant μ p F c → b ≤ᵐ[μ] c := by
  classical
  let S : Set ℝ := {s | ∃ b, Majorant μ p F b ∧ (∫ x, b x ∂μ) = s}
  obtain ⟨b₀, hb₀⟩ := hex
  have hS : S.Nonempty := ⟨_, b₀, hb₀, rfl⟩
  have hS₀ : BddBelow S := ⟨0, by
    rintro _ ⟨b, hb, rfl⟩
    exact integral_nonneg_of_ae hb.2.1⟩
  obtain ⟨s, _, hlim, hmem⟩ := exists_seq_tendsto_sInf hS hS₀
  choose B hB hInt using hmem
  let b (x : X) := ⨅ n : ℕ, max 0 (B n x)
  have hpos (x : X) : 0 ≤ b x := le_ciInf fun _ => le_max_left _ _
  have hle (n : ℕ) : b ≤ᵐ[μ] B n := by
    filter_upwards [(hB n).2.1] with x hx
    have hbdd : BddBelow (range (fun n : ℕ => max 0 (B n x))) :=
      ⟨0, forall_mem_range.mpr fun _ => le_max_left _ _⟩
    exact (ciInf_le hbdd n).trans_eq (max_eq_right hx)
  have hb : Majorant μ p F b := by
    refine ⟨(hB 0).1.mono' ?_ ?_, .of_forall hpos, fun i => ?_⟩
    · exact (AEMeasurable.iInf (fun n =>
        aemeasurable_const.max (hB n).1.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    · filter_upwards [hle 0] with x hx
      simpa only [Real.norm_of_nonneg (hpos x)] using hx
    · filter_upwards [ae_all_iff.mpr (fun n => (hB n).2.2 i)] with x hx
      exact le_ciInf fun n => (hx n).trans (le_max_right _ _)
  have hopt : (∫ x, b x ∂μ) ≤ sInf S := by
    apply ge_of_tendsto' hlim
    intro n
    rw [← hInt n]
    exact integral_mono_ae (hb.1.integrable hp) ((hB n).1.integrable hp) (hle n)
  refine ⟨b, hb, fun c hc => ?_⟩
  let d := fun x => min (b x) (c x)
  have hdpos : 0 ≤ᵐ[μ] d := by
    filter_upwards [hc.2.1] with x hx using le_min (hpos x) hx
  have hd : Majorant μ p F d := by
    refine ⟨hb.1.mono' ?_ ?_, hdpos, fun i => ?_⟩
    · exact (hb.1.aestronglyMeasurable.aemeasurable.min
        hc.1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · filter_upwards [hdpos] with x hx
      exact (Real.norm_of_nonneg hx).le.trans (min_le_left _ _)
    · filter_upwards [hb.2.2 i, hc.2.2 i] with x hx hy using le_min hx hy
  have hdb : d ≤ᵐ[μ] b := .of_forall fun _ => min_le_left _ _
  have heq := (integral_eq_iff_of_ae_le (hd.1.integrable hp) (hb.1.integrable hp) hdb).mp
    (le_antisymm (integral_mono_ae (hd.1.integrable hp) (hb.1.integrable hp) hdb)
      (hopt.trans (csInf_le hS₀ (show (∫ x, d x ∂μ) ∈ S from ⟨d, hd, rfl⟩))))
  filter_upwards [heq] with x hx using hx ▸ min_le_right (b x) (c x)

/-- Existence of the intrinsic partial derivatives in DLS Definition 0.5, for all
1 ≤ p ≤ ∞, on bounded open Euclidean domains. -/
theorem MemMetricSobolev.exists_least_bound {m Q : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Ω : Set (Source m)} (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} {u : Source m → Sym E Q} (hu : MemMetricSobolev Ω p u) :
    ∃ b, IsLeastSobolevBound Ω p u b := by
  let μ := volume.restrict Ω
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hbounded.measure_lt_top.ne
  obtain ⟨hp, _, b₀, hb₀⟩ := hu
  choose g hg using fun (j : Fin m) (T : Sym E Q) => (hb₀.2 T).2 j
  let F (j : Fin m) (T : Sym E Q) (x : Source m) := |g j T x|
  have hmaj (c : Fin m → Source m → ℝ) (hc : IsSobolevBound Ω p u c) (j : Fin m) :
      Majorant μ p (F j) (c j) := by
    refine ⟨(hc.1 j).1, (hc.1 j).2, fun T => ?_⟩
    obtain ⟨w, hw, hw', hle⟩ := (hc.2 T).2 j
    have he := (hg j T).2.1.ae_eq hΩ hw' ((hg j T).1.integrable hp) (hw.integrable hp)
    filter_upwards [he, hle] with x hx hy
    simpa only [F, hx] using hy
  choose b hb hleast using fun j => exists_least_majorant hp ⟨b₀ j, hmaj b₀ hb₀ j⟩
  refine ⟨b, ⟨fun j => ⟨(hb j).1, (hb j).2.1⟩, fun T => ?_⟩,
    fun c hc j => hleast j _ (hmaj c hc j)⟩
  exact ⟨(hb₀.2 T).1, fun j => ⟨g j T, (hg j T).1, (hg j T).2.1, (hb j).2.2 T⟩⟩

/-- Every W¹,² map on a bounded open set has a unique intrinsic Dirichlet energy. -/
theorem MemMetricSobolev.existsUnique_dirichletEnergy {m Q : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Ω : Set (Source m)} (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω)
    {u : Source m → Sym E Q} (hu : MemMetricSobolev Ω 2 u) : ∃! D, HasDirichletEnergy Ω u D := by
  obtain ⟨b, hb⟩ := hu.exists_least_bound hΩ hbounded
  exact ⟨_, ⟨hu, b, hb, rfl⟩, fun _ h => h.unique ⟨hu, b, hb, rfl⟩⟩

end BoundaryMinimizers
