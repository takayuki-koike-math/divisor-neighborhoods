# Divisor neighborhoods and Ueda theory

A partial Lean 4 formalization following version 7 of *Pseudoconvexity and Pseudoconcavity of Divisor Neighborhoods and Ueda Theory* by Takayuki Koike and Masakazu Takakura.

**Status.** The library proves parts of the arguments in Sections 2–4 and combines them into conditional results for Theorems 1.1–1.3 and Corollary 4.3. Instantiating the hypotheses on complex manifolds is still open. In particular, the results here do not certify the entire paper. The paper's TeX and private review notes are outside this repository.

The optional [ANNS, Oka and Ueda integrations](Bridges/README.md) extend the core with holomorphic jet sheaves, local metric and curvature calculations, tubular neighborhoods and Stokes theorems. See [Lemma 4.1](Bridges/MetricLemma.lean) for the construction and estimates of the metric and [Reduction.finite_type](Bridges/Reduction.lean) for the remaining geometric hypotheses in Theorem 1.3(1). This build requires separate source snapshots and adds 69 declarations to the audit.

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

**Section 4.** A cover models chart rings, overlap maps and lifts of generating sections. Different orders may use different refinements. The sheaf interpretation, the construction of the small-curvature metric in Lemma 4.1, the realization of the calculus and volume on a manifold, compact supports and the pointwise coefficient bounds remain open. `Growth.MetricInput.of_forms` constructs the integral data from the abstract calculus and these bounds. `Growth.TruncatedSurface` records the geometric information on the modified potential. The finite-type branch also requires Ueda's two growth theorems and comparison of the reference norm with distance.

For a single integer $μ>b+1$, `Growth.obstruction_at_order` rules out a lift at order $m_{max}(2μ+1)-1$ under the stated hypotheses. This gives an upper bound for the first failed order. The argument needs only one point of rank at least two for the modified potential. It does not assume compatibility of lifts across orders.

---

Version reference · SHA-256 of the v7 TeX source  
`6257feb9b25a064cedfb42a527e6c77a125d166d20b0f04e2d65920fcc79a1fa`
