module

public import QValuedFunctionsRevisited.MatchingTopology
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-! # Reconstruction from scalar distance probes

The dense-probe and extension steps in the proof of DLS Proposition 1.2(a).
The parameter space may be a closed interval and the dense subset the set
where all the scalar path representatives agree with their Sobolev classes.
-/

public section
namespace BoundaryMinimizers
open Set Metric
variable {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] {Q : ℕ}
attribute [local instance] matchingMetric

/-- Distances to every member of a dense sequence recover the matching metric. -/
theorem matchingDist_le_iff_probes (T : ℕ → Sym E Q) (hT : DenseRange T)
    (a b : Sym E Q) (C : ℝ) :
    matchingDist a b ≤ C ↔ ∀ n, |matchingDist a (T n) - matchingDist b (T n)| ≤ C := by
  change dist a b ≤ C ↔ ∀ n, dist (dist a (T n)) (dist b (T n)) ≤ C
  constructor
  · intro h n
    exact (dist_dist_dist_le_left a b _).trans h
  · intro h
    have H := hT.induction_on (p := fun z => dist (dist a z) (dist b z) ≤ C) b
      (isClosed_le (by fun_prop) continuous_const) h
    simpa using H

private theorem uniform_of_bound {A : Type*} [PseudoMetricSpace A] {F : A → Sym E Q}
    {v : A → ℝ} (hv : UniformContinuous v) (h : ∀ x y, dist (F x) (F y) ≤ dist (v x) (v y)) :
    UniformContinuous F := by
  rw [Metric.uniformContinuous_iff] at hv ⊢
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := hv ε hε
  exact ⟨δ, hδ, fun {x y} hxy => (h x y).trans_lt (he hxy)⟩

/-- A path given on a dense set and controlled there by its scalar distance probes
extends uniquely and has the same control at the endpoints and at all interior times. -/
theorem existsUnique_probe_extension [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set X} (hs : Dense s) (f : s → Sym E Q) (T : ℕ → Sym E Q) (hT : DenseRange T)
    {V : X → ℝ} (hV : UniformContinuous V)
    (hf : ∀ x y : s, ∀ n, |matchingDist (f x) (T n) - matchingDist (f y) (T n)| ≤
      dist (V x) (V y)) :
    ∃! F : X → Sym E Q, (∀ x : s, F x = f x) ∧
      ∀ x y, matchingDist (F x) (F y) ≤ dist (V x) (V y) := by
  let : ProperSpace (Sym E Q) := matching_properSpace
  have H (x y : s) : dist (f x) (f y) ≤ dist (V x) (V y) :=
    (matchingDist_le_iff_probes T hT _ _ _).mpr (hf x y)
  have hu := uniform_of_bound (A := ↥s) (F := f) (v := fun x : s => V x)
    (hV.comp uniformContinuous_subtype_val) H
  let F := hs.extend f
  have hF : Continuous F := (hs.uniformContinuous_extend hu).continuous
  have he (x : s) : F x = f x := hs.extend_eq hu.continuous x
  refine ⟨F, ⟨he, ?_⟩, fun G hG => ?_⟩
  · apply hs.denseRange_val.induction_on₂ (p := fun x y => dist (F x) (F y) ≤ dist (V x) (V y))
    · exact isClosed_le ((hF.comp continuous_fst).dist (hF.comp continuous_snd))
        ((hV.continuous.comp continuous_fst).dist (hV.continuous.comp continuous_snd))
    · intro x y
      simpa only [he] using H x y
  · have hc := (uniform_of_bound hV hG.2).continuous
    funext x
    exact hs.denseRange_val.induction_on (p := fun z => G z = F z) x
      (isClosed_eq hc hF) fun z => (hG.1 z).trans (he z).symm

end BoundaryMinimizers
