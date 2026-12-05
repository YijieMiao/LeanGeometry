# De Lellis–Spadaro: Q-valued functions revisited

Partial Lean 4.36 formalization of [arXiv:0803.0060v4](https://arxiv.org/abs/0803.0060v4). This standalone Lake package preserves the original declaration names. From this directory run `lake exe cache get` and `lake build`. The public entry point is [QValuedFunctionsRevisited.lean](QValuedFunctionsRevisited.lean). Use `import QValuedFunctionsRevisited` to load the formalization.

Coverage includes measurable and interval Sobolev selections (0.4, 1.2), Lipschitz decomposition (1.6), differentiability (1.13), embedding and retraction (2.1), White’s embedding (2.2), and separation (3.8). The sources also treat corrections to 1.12 and 3.7. General interior Hölder regularity and the planar classification (5.1) remain open in this project.
