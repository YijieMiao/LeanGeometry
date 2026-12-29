# Tosatti's KAWA lectures in Lean 4

[Source v5](https://arxiv.org/pdf/1508.04823v5) · [Status and code by item](docs/Checklist.md) · [Interactive dependency graph](docs/Dependencies.html) · [Dependency order](docs/order.tsv) · [Errata, counterexamples and corrections](docs/Errata.md) · [Historical axiom audit by item](docs/axioms.tsv)

[Integration and elliptic equations](QinBridge/) · [Independent review of the main statements](docs/IndependentReview.md) · [Limit mass review](docs/MassAudit.md) · [Verification report](docs/Verification.md) · [Recent proofs and outstanding hypotheses](docs/NewResults.md)

The tables here track the root library. The [supplementary research clients](../../examples/kawa/README.md)
have their own [cumulative index](../../examples/kawa/Index.md) and build.
The supplementary count already includes the library entries.

This project studies the Kähler–Ricci flow on compact Kähler manifolds. The lectures contain 52 numbered claims requiring proof. Of these, 15 are proved as stated and 1 has a counterexample on a disconnected manifold and a complete correction. The claims proved as stated are 2.2, 2.3, 3.3, 3.4, 3.7, 3.8, 3.9, 3.10, 4.6, 4.10, 4.11, 4.15, 5.6, 5.18 and 6.4. Lemma 2.1 also has a complete proof under the usual connectedness convention. It counts only in the counterexample and correction column. The checklist reflects the project's mathematical review and Lean checks. The author of the lectures has yet to confirm it.

| Scope | Total | Original claim proved | Definition implemented | Counterexample and correction proved | Partial | Incomplete |
|---|---|---|---|---|---|---|
| Numbered claims requiring proof | 52 | 15 | 0 | 1 | 17 | 19 |
| All tracked items, including unnumbered steps, examples, questions and conjectures | 275 | 52 | 24 | 3 | 56 | 140 |

The other two counterexamples and corrections concern the boundary convention for the Kähler cone in dimension zero on p. 5 and a missing power in the scalar trace estimate on p. 41. For Theorem 5.23 the counterexample is established at the level of a flat metric quotient. The Riemannian distance defined by the tensor still needs to be related to the quotient distance. See the [scope notes](docs/Errata.md).

## Main results available to clients

- [Lemma 2.1](../../LeanGeometry/Geometry/Kahler/Potential.lean) constructs a smooth real potential for each exact real (1,1)-form on a compact Kähler manifold and proves uniqueness up to a constant on each component. Uniqueness up to one global constant is equivalent to preconnectedness. [Two concrete counterexamples](../../LeanGeometry/Geometry/Kahler/Disconnected.lean) include the disjoint union of two copies of any nonempty compact Kähler manifold. See the [tests of each quantifier](../../test/LeanGeometryTests/Kahler/Integration/Checks/PoissonPublic.lean).
- [Proposition 6.4](../../LeanGeometry/KahlerRicciFlow/CalabiYau.lean) proves that for a given long-time solution, the volume is uniformly bounded above if and only if the real first Chern class vanishes. Both volume conventions have [full-type tests](../../test/LeanGeometryTests/Kahler/Integration/Checks/CalabiYau.lean). The proof solves the Poisson equation componentwise for a constant-trace representative and uses the volume polynomial and variation of the trace.
- The [volume criterion in §4](../../LeanGeometry/KahlerRicciFlow/NoncollapseCriterion.lean) proves that noncollapsing at a finite positive terminal time is equivalent to the limiting class being nef and big. It applies to any representative. The singularity formation set and the Null subvarieties still need separate treatment.
- The [numerical dimension result in §6](../../LeanGeometry/KahlerRicciFlow/NumericalGrowth.lean#L22) gives the volume growth exponent of any solution defined for all nonnegative times on a nonempty compact manifold. For a natural number $k$, two-sided bounds using $(1+t)^k$ for all nonnegative times or $t^k$ for $t\ge1$ are each equivalent to $k=\nu(K_X)$, independently of the initial metric. The [leading term and remainder](../../LeanGeometry/KahlerRicciFlow/CanonicalGrowth.lean#L57) retain the $2\pi$ normalization. Equality with the Kodaira dimension, required for Conjecture 6.3, remains open.

## Finding declarations and dependencies

After unpacking the source, open [docs/Dependencies.html](docs/Dependencies.html) in a browser. Filter by number, status or Lean name and inspect direct prerequisites, later items that use the result and the full set of prerequisites. The 275 checklist items, equations and references together form 498 nodes. On GitHub, use the [checklist](docs/Checklist.md) directly.

The [progress table](docs/progress.tsv) pairs each declaration with its
current defining module and line. The [import guide](../../docs/kawa-imports.md)
lists extra imports for callers of split modules. Keep the prerequisites
in the notes separate from dependencies in the compiled proofs.

## Reproducing the checks

Run from the root of LeanGeometry with the [pinned toolchain](../../lean-toolchain)
and [root dependency lock](../../lake-manifest.json).

```sh
lake build --wfail @ @/LeanGeometryTests
lake env python3 -B scripts/check_kawa.py
cmp .lake/kawa-audit/axioms.tsv docs/kawa-audits/axioms.tsv
cmp .lake/kawa-audit/edges.tsv docs/kawa-audits/edges.tsv
python3 -B scripts/kawa/catalog.py --check
node scripts/kawa/check_explorer.cjs
```

Use the [lecture import](../../LeanGeometry/KahlerRicciFlow.lean),
the [negative class supplement](../../LeanGeometry/KahlerRicciFlow/NegativeClass.lean)
or the [integration import](../../LeanGeometry/KahlerRicciFlow/PotentialAndVolume.lean).
The last includes all three sets of results. The [lecture](../../test/LeanGeometryTests/Kahler/Lecture/)
and [integration](../../test/LeanGeometryTests/Kahler/Integration/) clients test
the original calls. The [audit](../../scripts/check_kawa.py) checks public and
private records, repeated names, transitive axioms and direct proof dependencies.
It writes fresh tables to `.lake/kawa-audit/`. Compare both tables with
the tracked [axioms](../../docs/kawa-audits/axioms.tsv) and
[edges](../../docs/kawa-audits/edges.tsv) before using the catalog.
Run the [kernel checks](../../scripts/kawa/README.md)
separately. After editing the progress table or moving a declaration within
its file, build the affected module and run `python3 -B scripts/kawa/catalog.py`.
This regenerates the checklist and offline graph and repairs stale line
numbers in the table using Lean's declaration index. Review the changes and
run the two index checks above. A change of provider still requires review.
The graph test uses a local DOM test double.

YijieMiao contributed the [original development](https://github.com/FilSid/LeanGeometry/tree/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA).
It includes the original Lake projects, source links, independent clients,
dependency locks and verification tools. The retained [verification report](docs/Verification.md),
audit tables and source reviews describe their own revisions. See the
[credits](../../README.md#credit-and-license) and [integration record](../../roadmap/p8-results.md)
for attribution, additional checks and their scope.

## Main gaps and references

1. As on [p. 4](https://arxiv.org/pdf/1508.04823v5#page=4), the [injection from H¹˒¹ into real de Rham cohomology](../../LeanGeometry/Geometry/Kahler/Potential.lean) has been proved using Lemma 2.1. Finite dimensionality still requires the corresponding theorem for compact manifolds. For the analytic background to the potential equation see [Błocki, Lemma 1.2](https://gamma.im.uj.edu.pl/~blocki/events/tln.pdf#page=4).
2. [Theorem 3.5](../../LeanGeometry/KahlerRicciFlow/ScalarLogFlow.lean) reduces to a fully nonlinear scalar parabolic equation. Results proved include [initial compatibility to arbitrary order and smooth cutoffs](../../LeanGeometry/KahlerRicciFlow/InitialJets.lean), [positivity of the principal symbol](../../LeanGeometry/KahlerRicciFlow/ParabolicSymbol.lean), [convergence of the actual residual under coordinate shifts](../../LeanGeometry/KahlerRicciFlow/ShiftJets.lean) and [uniqueness](../../LeanGeometry/KahlerRicciFlow/FlowUniqueness.lean). The [trial perturbation](../../LeanGeometry/KahlerRicciFlow/TrialHeat.lean) reaches the scalar equation through both endpoints, conditional on [zero-initial linear solvability](../../LeanGeometry/KahlerRicciFlow/HeatDomain.lean) on a concrete complete graph. [Recovery of the unique flow](../../LeanGeometry/KahlerRicciFlow/HeatRecovery.lean) uses smoothness only on a shorter interval. The [forcing approximation](../../LeanGeometry/KahlerRicciFlow/HeatApproximation.lean) reduces the order-two zero-trace solver to smooth data and two estimates. [Time freezing](../../LeanGeometry/KahlerRicciFlow/HeatBounds.lean) derives both estimates and full zero-data graph solvability from autonomous solvability for all chart data at each trial slice. [The combined construction](../../LeanGeometry/KahlerRicciFlow/HeatConstruction.lean) uses only one exponent and obtains the initial smooth extension from continuous spatial jets. Proving autonomous solvability on the manifold and the spatial bootstrap remains open. See [Amann's linear parabolic theory](https://arxiv.org/abs/1602.02232).
3. [Theorem 3.11](../../LeanGeometry/KahlerRicciFlow/CalabiInvariant.lean) now has a [localized first-derivative estimate](../../LeanGeometry/KahlerRicciFlow/CalabiUniform.lean) for global flows with finite or infinite endpoints from local comparison. The [Kato inequality](../../LeanGeometry/KahlerRicciFlow/CalabiKato.lean) is proved. The [heat identity](../../LeanGeometry/KahlerRicciFlow/CalabiSpace.lean) isolates the negative dissipation. The [background contraction](../../LeanGeometry/KahlerRicciFlow/CalabiBackgroundBound.lean) is uniformly controlled. [Intrinsic first-order control](../../LeanGeometry/KahlerRicciFlow/CalabiIntrinsic.lean) holds with the background Hermitian contraction on arbitrary compact subsets. Flows defined only on the open set and all higher orders remain open. See [Sherman and Weinkove](https://arxiv.org/abs/1107.1853). For [Theorem 3.1](../../LeanGeometry/KahlerRicciFlow/FlowMaximal.lean), [local bounds on positive-order derivatives](../../LeanGeometry/KahlerRicciFlow/TerminalMetric.lean) yield a smooth terminal potential and positive definiteness at terminal time. Short-time existence, positive-order estimates and continuation are still needed.
4. For [Theorem 5.2](../../LeanGeometry/KahlerRicciFlow/TensorLimit.lean), the results in the negative class case establish weak trace convergence and the Einstein equation for subsequential limits that are smooth closed forms. Given a solution for all nonnegative times as in §5, [equivalent criteria for compactness and convergence](../../LeanGeometry/KahlerRicciFlow/FlowCompactness.lean) are proved. After [reduction to the midpoint of a unit time interval](../../LeanGeometry/KahlerRicciFlow/Midpoint.lean), interior estimates of positive order independent of the initial data are still needed. The [mass calculation on p. 42](../../LeanGeometry/KahlerRicciFlow/GeneralMass.lean) holds for a given normalized flow and corresponding barrier. The general barrier with pole set exactly Null required in 5.3 still needs to be constructed.

For further items see the [full data](docs/progress.tsv) and [numbered references](docs/references.tsv). The repository includes formalization source files, independent tests and research records. Literature links point to public versions.
