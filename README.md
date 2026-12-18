# Divisor neighborhoods and Ueda theory

A partial Lean 4 formalization following version 7 of *Pseudoconvexity and Pseudoconcavity of Divisor Neighborhoods and Ueda Theory* by Takayuki Koike and Masakazu Takakura.

The [manifold proofs](Bridges/README.md) follow §4 of the manuscript. The main entry point is [`VersionSeven.theorem_1_3_1_v7`](Bridges/ProofV7Statement.lean). It treats a nonzero effective divisor with compact connected support in a Kähler neighborhood. The support may be singular and multiplicities are allowed.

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

The project pins Lean and mathlib to `v4.37.0-rc1`. The [manifest](lake-manifest.json) records the dependency revisions. [Audit.lean](Audit.lean) displays five theorem statements, prints the axiom dependencies of 23 declarations and checks three examples. The expected axioms are subsets of `propext`, `Classical.choice` and `Quot.sound`. A hypothesis appears in the statement of a theorem, so reading the types is essential even when the axiom check is clean.

Import `DivisorNeighborhoods` for the mathlib-only core. All declarations below live under that namespace.

## Guide to the arguments

| Version 7 | Lean entry point | What the proof establishes |
| --- | --- | --- |
| §2, (2.2)–(2.7) | [Trace](DivisorNeighborhoods/Trace.lean) · `weak_dirichlet`, `dirichlet_convergence`, `local_hessian_limit` | The diagonal wedge identity, Riesz representation, convergence on nested dense subspaces and the limiting lower bound from weak Hessian and strong trace convergence. |
| Theorem 1.1, (2.9)–(2.11) | [Trace](DivisorNeighborhoods/Trace.lean) · `intersection_of_local_exhaustions` | Cancellation of partition errors, the energy identity, nonpositivity of the intersection number and equality exactly when an allowed correction cancels the curvature. |
| Theorem 1.1, last step | [Levels](DivisorNeighborhoods/Levels.lean) · `regular_level_basis` | A connected neighborhood basis with compact frontier in small selected levels of a continuous radius. |
| Theorem 1.2 | [Gamma](DivisorNeighborhoods/Gamma.lean) · `iterate_ne_id_germ`, `dense_gamma_parameters` | Nonperiodicity of the quadratic germ, openness of the size conditions under transport, Baire selection on the circle and the three properties for a dense set of parameters in the given family. |
| §3, connected boundary | [Collar](DivisorNeighborhoods/Collar.lean) · `connected_high_levels`, `compact_high_levels` | Connectedness of a circle bundle and control of the entire high level inside a polar chart, using an outer bound. |
| §4, (4.1), (4.6) | [Cutoff](DivisorNeighborhoods/Cutoff.lean), [Ideals](DivisorNeighborhoods/Ideals.lean), [Frames](DivisorNeighborhoods/Frames.lean) | Construction of the smooth convex truncation, both inclusions of ideal powers and restriction of compatible lifted units with prescribed reduction. |
| (4.10)–(4.15) | [Forms](DivisorNeighborhoods/Forms.lean) · `Calculus.band_identity`, [Transfer](DivisorNeighborhoods/Transfer.lean) · `Level.toBandData` | Signs in the two cutoff rules, cancellation by alternation, transfer of $dd^c$ by Stokes and the three signed integral identities. |
| Lemma 4.2, (4.7)–(4.17) | [MassIntegrals](DivisorNeighborhoods/MassIntegrals.lean), [Mass](DivisorNeighborhoods/Mass.lean) | Uniform integral bounds from pointwise bounds on moving bands, exponential decay and monotone convergence. `regular_tendsto` gives the common limit. `regular_zero` uses the mass estimate to prove vanishing. |
| Theorem 1.3(1), Corollary 4.3 | [Growth](DivisorNeighborhoods/Growth.lean) · `finite_type`, `rank_bound`, `tangential_zero` | Mass zero forces ambient rank at most one. A separate boundary Stokes identity and a positive trace factor force all tangential eigenvalues to vanish. |
| Theorem 1.3(2) | [Order](DivisorNeighborhoods/Order.lean), [Obstruction](DivisorNeighborhoods/Obstruction.lean) · `coverType_eq_infimum` | Transfer across comparable distances, the intermediate exponent argument, and the infimum formula for the first failed extension, including the empty set in infinite type. |

## Reading the hypotheses of the core

**Section 2.** `Trace.SmoothExhaustion` records local variational solutions, the smooth Stokes identity, the sign of the Levi term and the identified weak and strong limits. The Sobolev spaces and exhaustions on the manifold, elliptic regularity, the geometric derivation of (2.9) and the Poisson trace equation remain inputs. The subspace `D` in the equality statement models Hessians of smooth real functions with square-integrable Hessian. Converting curvature cancellation into unitary flat frames and realizing the regular levels as Levi-flat boundaries are geometric steps still to supply.

**Section 3.** The surface family, the embedded elliptic curves, the holonomy interpretation, local transport of domains and the Ueda and Koike–Ogawa results are inputs. The final deduction uses Koike–Ogawa 1.2(iii) and 1.5 as in v7. The collar proof assumes a polar normal form. It supplies the connectedness argument separately. The hypothesis `hUeda` in `Gamma` still includes existence of the required domains with connected boundary.

**Section 4.** The core uses chart rings, transition maps, lifts and an abstract integration calculus. The [optional build](Bridges/README.md) constructs the equations, smooth reference metric, Kähler integration calculus and the modules on the infinitesimal neighborhoods. Theorem 1.3(2) still uses the smooth curve interpretation of Ueda type, the cited growth theorems and comparison with distance.

---

Version reference · SHA-256 of the v7 TeX source  
`6257feb9b25a064cedfb42a527e6c77a125d166d20b0f04e2d65920fcc79a1fa`
