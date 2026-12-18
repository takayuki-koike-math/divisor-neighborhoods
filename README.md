# Divisor neighborhoods and Ueda theory

A partial Lean 4 formalization following version 7 of *Pseudoconvexity and Pseudoconcavity of Divisor Neighborhoods and Ueda Theory* by Takayuki Koike and Masakazu Takakura.

The optional [ANNS, Oka and Ueda build](Bridges/README.md) now proves **Theorem 1.3(1)** on a Kähler neighborhood presented by holomorphic divisor equations. It also proves the mass vanishing in Lemma 4.2 and the compact Levi-flat level assertion of Corollary 4.3. The form calculus, volume, Stokes identities and coefficient estimates that appear in the earlier `Reduction.LocalForms` interface are constructed in this build.

- [VersionSeven.theorem_1_3_1](Bridges/VersionSeven.lean) excludes an extension of the prescribed generator at some positive order. The same file constructs a comparison cover from the given flat structure.
- [VersionSeven.first_obstruction](Bridges/UniformOrder.lean) gives a uniform upper bound for the first failure on every such refinement. [JetOrder](Bridges/JetOrder.lean) uses actual sections of the Ueda jet sheaf.
- [TangentWedge](Bridges/TangentWedge.lean) proves the top-degree identities on the tangent space. [Calibration](Bridges/Calibration.lean) verifies the factor $n!$ for the standard quadratic potential.
- [VersionSeven.lemma_4_2](Bridges/Lemma42.lean), [equation_4_3](Bridges/Equation43.lean), [equation_4_17](Bridges/Equation417.lean) and [corollary_4_3](Bridges/Corollary43.lean) use the smooth manifold forms and integrals.

The **mathlib-only core** below proves parts of Sections 2–4, with geometric inputs in the theorem statements. Separate source snapshots are needed to run the manifold proofs. The paper as a whole remains partially formalized. Its TeX and private review notes are outside this repository.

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

**Section 4.** The core uses chart rings, transition maps, lifts and an abstract integration calculus. The [optional build](Bridges/README.md) realizes these steps for Theorem 1.3(1) using local Cartier equations, the reference metric in frames, a unitary flat comparison bundle, a Kähler form and the original smooth plurisubharmonic function. The proof constructs the small-curvature metric from one finite-order extension and derives the required rank estimate on a punctured neighborhood. Theorem 1.3(2) still uses Ueda's two growth theorems and comparison with distance as external hypotheses.

For a single integer $\mu>b+1$, an upper bound on the first failed order is $m(2\mu+1)-1$, where $m$ bounds the branch multiplicities. [Equations.uniform_obstruction](Bridges/UniformOrder.lean) chooses the same $m$ before the potential, reference metric and comparison refinement are specified. The lift at each order can be chosen independently.

---

Version reference · SHA-256 of the v7 TeX source  
`6257feb9b25a064cedfb42a527e6c77a125d166d20b0f04e2d65920fcc79a1fa`
