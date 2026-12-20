# Divisor neighborhoods and Ueda theory

A partial Lean 4 formalization following version 7 of *Pseudoconvexity and Pseudoconcavity of Divisor Neighborhoods and Ueda Theory* by Takayuki Koike and Masakazu Takakura.

The [manifold proofs](Bridges/README.md) cover steps in §§2–4. For Theorem 1.1 see [the proof from the hypotheses of v7](Bridges/TraceGTProofV7.lean). For Theorem 1.3(1) see [`VersionSeven.theorem_1_3_1_of_retraction_v7`](Bridges/FlatExtensionV7.lean). It treats a nonzero effective divisor with compact connected support in a Kähler neighborhood. The support may be singular and multiplicities are allowed.

From the chosen unitary flat structure on $[D]|_Y$ and the continuous retraction supplied by the deformation retraction in v7, [the flat extension](Bridges/FlatExtensionV7.lean), its identification on $Y$ and the initial generating section are constructed in Lean. The existence of the retraction is assumed. Under the rank and growth hypotheses on the punctured neighborhood the section fails to lift as a generator at some positive order. The same construction applies to Corollary 4.3 under its infinite-type hypothesis.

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

**Theorem 1.1.** [`Trace.theorem_1_1_v7_complete`](Bridges/TraceGTProofV7.lean) proves the degree inequality, the equality criterion and the conclusions about the canonical section and Levi-flat neighborhoods. It starts with the effective Weil divisor in [the direct proof](Bridges/TraceResolutionProofV7.lean). It applies the direct Poincaré–Lelong formula of ANNS III.2.99 in (2.8). The [integral over each component](Bridges/README.md#integration-over-singular-components-in-28) is taken on its regular part, with the multiplicity of the local equation. This constructs the current in all dimensions $n\geq 2$ without assuming resolution of singularities.

The local-equation version [`Trace.theorem_1_1_degree_v7`](Bridges/TraceDegreeProofV7.lean) gives the conclusions for every smooth Hermitian metric on $[D]$ over $X$. It proves [metric independence](Bridges/TraceDegreeAmbientV7.lean) and [identifies the degree](Bridges/TraceDegreeIdentificationV7.lean) from the introduction with the pairing on $\Omega$ in (2.9). The [proof on the domain](Bridges/TracePoincareProofV7.lean) uses the connectedness of $X$ and constructs its [Kähler volume](Bridges/TraceAmbientAtlasV7.lean) and [divergence operator](Bridges/TraceDivergenceV7.lean). [Lemma 2.1](Bridges/TraceDirichletLemmaV7.lean) proves existence and uniqueness in the Dirichlet graph and interior regularity for smooth loads. Its [Poincaré estimate](Bridges/TracePoincareV7.lean) follows from zero extension. For the smooth sublevels in Lemma 2.3, the proof derives [zero boundary values](Bridges/TraceZeroTraceV7.lean) and uses [boundary Stokes](Bridges/TraceBoundaryIntegralV7.lean). The [boundary regularity proof](Bridges/README.md#boundary-regularity-in-lemma-23) establishes the smooth extension used in Lemma 2.3 (Gilbarg–Trudinger, Theorem 8.13).

On surfaces [`Trace.theorem_1_1_surface_v7`](Bridges/TraceSurfaceProofV7.lean) identifies $q_\omega(D)$ with the integer $D\cdot D$ of [ANNS III.2.144](Bridges/README.md#self-intersection-on-a-surface). [`Trace.theorem_1_1_surface_v7_complete`](Bridges/TraceGTSurfaceV7.lean) gives the sign and equality criterion for this integer.

**Theorem 1.2.** The [suspension charts](Bridges/GammaGluingV7.lean) give a complex threefold, a holomorphic submersion and a smooth divisor identified with the product over the parameter. On its fibers the proof constructs [retractions and excludes class $(\beta)$](Bridges/GammaFlatV7.lean). It proves [infinite type for a parameter of infinite order](Bridges/GammaOrdersV7.lean) from the transverse changes. Topological gluing, tube data, the holonomy along the specified loops, finite-type inputs and parts of the classification remain open.

**Theorem 1.3(2).** The [order comparison](Bridges/CurveIntrinsicV7.lean) identifies the type defined by transverse equations with the first failed lift of the fixed generator. The unitary frames of the restricted divisor line in v7 can also be [obtained from normal frames](Bridges/CurveNormalV7.lean) using the conormal sheaf. The [growth argument](Bridges/CurveGrowthV7.lean) still takes the Kähler neighborhood, unitary flatness and the two cited analytic results of Ueda at positive finite type as inputs.

The [optional build](Bridges/README.md#reproduce-the-optional-build) uses [ANNS v0.69.0](https://github.com/takayuki-koike-math/anns-lean/tree/v0.69.0), including I.8.40, III.2.99, curve normalization and the Oka sources.

---

Version reference · SHA-256 of the v7 TeX source  
`6257feb9b25a064cedfb42a527e6c77a125d166d20b0f04e2d65920fcc79a1fa`
