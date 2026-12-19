# Divisor neighborhoods and Ueda theory

A partial Lean 4 formalization following version 7 of *Pseudoconvexity and Pseudoconcavity of Divisor Neighborhoods and Ueda Theory* by Takayuki Koike and Masakazu Takakura.

The [manifold proofs](Bridges/README.md) cover steps in §§2–4. The most complete result is [`VersionSeven.theorem_1_3_1_v7`](Bridges/ProofV7Statement.lean). It treats a nonzero effective divisor with compact connected support in a Kähler neighborhood. The support may be singular and multiplicities are allowed.

The flat extension and the generating section on the reduced support are fixed as in the manuscript. The function is defined on the punctured neighborhood. The conclusion is that the section fails to lift as a generator at some positive order.

1. [Lemma 4.1](Bridges/OpenCriterion.lean) restricts a lift to the required thickening of the divisor, glues the metric, and obtains both curvature estimates for that metric.
2. [Lemma 4.2](Bridges/Lemma42.lean) uses the strict inequality $\mu>b+1$ and the cutoff integral estimates. [Equation (4.17)](Bridges/Equation417.lean) separates equality of the limits from vanishing by (4.7).
3. [Theorem 1.3(1)](Bridges/ProofV7Statement.lean) rules out infinite type by the rank contradiction. [Corollary 4.3](Bridges/OpenCriterion.lean) treats the high regular levels.

The [coefficient calculation](Bridges/LectureMatrix.lean) and [equation (2.2)](Bridges/LectureIdentity.lean) use the exterior algebra from ANNS. The separate **mathlib-only core** below proves parts of §§2–4 with geometric inputs recorded in the types. The paper as a whole remains partially formalized.

## Build and inspect

With Elan installed, run the following commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The project pins Lean and mathlib to `v4.37.0-rc1`. The [manifest](lake-manifest.json) records the dependency revisions. [Audit.lean](Audit.lean) displays ten theorem statements, prints the axiom dependencies of 38 declarations and checks three examples. The expected axioms are subsets of `propext`, `Classical.choice` and `Quot.sound`. A hypothesis appears in the statement of a theorem, so reading the types is essential even when the axiom check is clean.

Import `DivisorNeighborhoods` for the mathlib-only core. All declarations below live under that namespace.

## Guide to the arguments

| Version 7 | Lean entry point | What the proof establishes |
| --- | --- | --- |
| §2, (2.2)–(2.7) | [Trace](DivisorNeighborhoods/Trace.lean) · `weak_dirichlet`, `hessian_subsequence`, `DirichletExhaustion.toSmooth` | The diagonal wedge identity, Riesz representation, strong convergence of the solutions and traces, weak subsequence extraction for Hessians and identification by test pairings. |
| Theorem 1.1, (2.9)–(2.11) | [Trace](DivisorNeighborhoods/Trace.lean) · `intersection_of_dirichlet_exhaustions` | Cancellation of partition errors, the energy identity, nonpositivity of the intersection number and equality exactly when an allowed correction cancels the curvature. |
| Theorem 1.1, last step | [Levels](DivisorNeighborhoods/Levels.lean) · `regular_level_basis` | A connected neighborhood basis with compact frontier in small selected levels of a continuous radius. |
| Theorem 1.2 | [Gamma](DivisorNeighborhoods/Gamma.lean) · `iterate_ne_id_germ`, `lemma_3_1`, `dense_gamma_parameters_v7` | Nonperiodicity of the quadratic germ, the open dense tube conditions, Baire selection on the circle and the three properties for a dense set of parameters in the given family. |
| §3, connected boundary | [Collar](DivisorNeighborhoods/Collar.lean) · `connected_high_levels`, `compact_high_levels` | Connectedness of the circle bundle. `Gamma.UedaChart.hasBasis` identifies high superlevels with disk neighborhoods and their frontiers with the full levels inside the given normal neighborhood. |
| §4, (4.1), (4.6) | [Cutoff](DivisorNeighborhoods/Cutoff.lean), [Ideals](DivisorNeighborhoods/Ideals.lean), [Frames](DivisorNeighborhoods/Frames.lean) | Construction of the smooth convex truncation, both inclusions of ideal powers and restriction of compatible lifted units with prescribed reduction. |
| (4.10)–(4.15) | [Forms](DivisorNeighborhoods/Forms.lean) · `Calculus.band_identity`, [Transfer](DivisorNeighborhoods/Transfer.lean) · `Level.toBandData` | Signs in the two cutoff rules, cancellation by alternation, transfer of $dd^c$ by Stokes and the three signed integral identities. |
| Lemma 4.2, (4.7)–(4.17) | [MassIntegrals](DivisorNeighborhoods/MassIntegrals.lean), [Mass](DivisorNeighborhoods/Mass.lean) | Uniform integral bounds from pointwise bounds on moving bands, exponential decay and monotone convergence. `regular_tendsto` gives the common limit. `regular_zero` uses the mass estimate to prove vanishing. |
| Theorem 1.3(1), Corollary 4.3 | [Growth](DivisorNeighborhoods/Growth.lean) · `finite_type`, `rank_bound`, `tangential_zero` | Mass zero forces ambient rank at most one. A separate boundary Stokes identity and a positive trace factor force all tangential eigenvalues to vanish. |
| Theorem 1.3(2) | [Order](DivisorNeighborhoods/Order.lean), [Obstruction](DivisorNeighborhoods/Obstruction.lean) · `coverType_eq_infimum` | Transfer across comparable distances, the intermediate exponent argument, and the infimum formula for the first failed extension, including the empty set in infinite type. |

## What remains conditional

**Theorem 1.1.** [The local proof](Bridges/TraceSteinV7.lean) constructs the [energy spaces](Bridges/TraceEnergyV7.lean) and bounds the [error operators](Bridges/TraceBoundsV7.lean) in Lemma 2.2. For (2.8) it constructs the [test forms in each chart](Bridges/TraceTransportV7.lean), proves compatibility with $d$ and $d^c$, and derives the [mixed derivatives](Bridges/TraceChartFormsV7.lean) and [horizontal tests](Bridges/TraceMixedV7.lean). The metric and volume in these charts, integration sources, the measurable gradient frame, elliptic estimates and [other inputs](Bridges/README.md#theorem-11) remain explicit.

**Theorem 1.2.** From the [suspension charts and their overlap equations](Bridges/GammaGluingV7.lean), the proof constructs the complex threefold, the holomorphic submersion and the smooth divisor identified with the [product](Bridges/GammaProductV7.lean) over the parameter. It uses these in the [flow argument](Bridges/GammaHolonomyV7.lean) of Lemma 3.1. The topological gluing, the holonomy along the specified loops, tube data, Ueda's potentials and the classification results remain to be justified.

**Theorem 1.3(2).** The [order comparison](Bridges/CurveComparisonV7.lean) uses the fixed flat extension and generator of v7. The [growth argument](Bridges/CurveGrowthV7.lean) compares the absolute value of any transverse defining equation with both the reference norm and distance to the curve. For the lower bound, constancy near a single point suffices. The Kähler neighborhood, the flat data and the two cited results of Ueda at positive finite type remain inputs.

The [optional build](Bridges/README.md#reproduce-the-optional-build) uses [ANNS v0.62.0](https://github.com/takayuki-koike-math/anns-lean/tree/v0.62.0), including III.2.99 and the Oka sources.

---

Version reference · SHA-256 of the v7 TeX source  
`6257feb9b25a064cedfb42a527e6c77a125d166d20b0f04e2d65920fcc79a1fa`
