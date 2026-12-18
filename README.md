# Divisor neighborhoods and Ueda theory

A partial Lean 4 formalization following version 7 of *Pseudoconvexity and Pseudoconcavity of Divisor Neighborhoods and Ueda Theory* by Takayuki Koike and Masakazu Takakura.

The [ANNS, Oka and Ueda build](Bridges/README.md) proves **Theorem 1.3(1)** for a nonzero effective Weil divisor on a Kähler neighborhood. The support can be singular and the divisor may have multiplicities. The comparison is made on the closed complex spaces $Y_k=(Y,\mathcal O_X/\mathcal I_Y^{k+1})$ and $(j+1)D=(Y,\mathcal O_X/\mathcal I_D^{j+1})$.

- [Theorem 1.3(1)](Bridges/ProofV7Statement.lean) takes a function defined only on the punctured neighborhood. The Kähler form and the smooth Hermitian metric used in the growth bound may be defined on two other neighborhoods. It proves existence and uniqueness of the first failed order for each prescribed generator, with one bound for all choices of the flat extension. [OpenTheorem](Bridges/OpenTheorem.lean) uses the same radius bound in a system of local frames.
- [LectureMatrix](Bridges/LectureMatrix.lean) derives the trace, mixed and square coefficients from the determinant in the ANNS exterior algebra. [LectureIdentity](Bridges/LectureIdentity.lean) proves (2.2). [LecturePower](Bridges/LecturePower.lean) reads off the rank from the actual exterior powers.
- [Lemma 4.1](Bridges/ThickGluing.lean) constructs a metric and a smooth primitive divisible to the prescribed order, starting from one comparison on $(2\mu+1)D$. [PrimitiveV7All](Bridges/PrimitiveV7All.lean) includes the restriction from $Y_k$. [Lemma 4.2](Bridges/EdgeOverMass.lean) proves integrability and zero mass for the Kähler volume by Stokes and the curvature bound. [ProofV7Integrals](Bridges/ProofV7Integrals.lean) constructs `Reduction.LocalForms` for all smooth local metrics and admissible cutoffs on a common domain, then proves vanishing for the prepared metrics.
- [Corollary 4.3](Bridges/OpenCriterion.lean) gives a neighborhood basis with smooth compact Levi-flat frontiers. See also the [boundary identity (4.3)](Bridges/LectureBoundary.lean) and the [mass limit (4.17)](Bridges/BandLimit.lean).
- [EdgeRigidity](Bridges/EdgeRigidity.lean) proves two vanishing equations on the punctured domain under the zero collar assumption of Lemma 4.2. [EdgeRadialPicard](Bridges/EdgeRadialPicard.lean) uses them to weaken the hypotheses on high points.

The **mathlib-only core** below proves parts of Sections 2–4, with geometric inputs in the theorem statements. Separate source snapshots are needed to run the manifold proofs. The paper as a whole remains partially formalized. Its TeX and private review notes are outside this repository.

## Build and inspect

With Elan installed, run the following commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The project pins Lean and mathlib to `v4.37.0-rc1`. The [manifest](lake-manifest.json) records the dependency revisions. [Audit.lean](Audit.lean) displays eight theorem statements, prints the axiom dependencies of 38 declarations and checks three examples. The expected axioms are subsets of `propext`, `Classical.choice` and `Quot.sound`. A hypothesis appears in the statement of a theorem, so reading the types is essential even when the axiom check is clean.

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
| (4.16)–(4.17), endpoint | [BandVolume](DivisorNeighborhoods/BandVolume.lean) · `Mass.BandData.key_on_band`, [Endpoint](DivisorNeighborhoods/Endpoint.lean) · `Mass.mass_zero_at_endpoint` | Keep the volume of the moving band to obtain vanishing even for $\mu=b+1$. |
| Theorem 1.3(1), Corollary 4.3 | [Growth](DivisorNeighborhoods/Growth.lean) · `finite_type`, `rank_bound`, `tangential_zero` | Mass zero forces ambient rank at most one. A separate boundary Stokes identity and a positive trace factor force all tangential eigenvalues to vanish. |
| Theorem 1.3(2) | [Order](DivisorNeighborhoods/Order.lean), [Obstruction](DivisorNeighborhoods/Obstruction.lean) · `coverType_eq_infimum` | Transfer across comparable distances, the intermediate exponent argument, and the infimum formula for the first failed extension, including the empty set in infinite type. |

## Reading the hypotheses of the core

**Section 2.** `Trace.SmoothExhaustion` records local variational solutions, the smooth Stokes identity, the sign of the Levi term and the identified weak and strong limits. The Sobolev spaces and exhaustions on the manifold, elliptic regularity, the geometric derivation of (2.9) and the Poisson trace equation remain inputs. The subspace `D` in the equality statement models Hessians of smooth real functions with square-integrable Hessian. Converting curvature cancellation into unitary flat frames and realizing the regular levels as Levi-flat boundaries are geometric steps still to supply.

**Section 3.** The surface family, the embedded elliptic curves, the holonomy interpretation, local transport of domains and the Ueda and Koike–Ogawa results are inputs. The final deduction uses Koike–Ogawa 1.2(iii) and 1.5 as in v7. The collar proof assumes a polar normal form. It supplies the connectedness argument separately. The hypothesis `hUeda` in `Gamma` still includes existence of the required domains with connected boundary.

**Section 4.** The core uses chart rings, transition maps, lifts and an abstract integration calculus. The [optional build](Bridges/README.md) constructs the equations, smooth reference metric, Kähler integration calculus and the modules on the infinitesimal neighborhoods. Theorem 1.3(2) still uses the smooth curve interpretation of Ueda type, the cited growth theorems and comparison with distance.

Let $m_{\max}$ be the largest coefficient of $D$. For every integer $\mu\ge b+1$, no unitary flat bundle defined near $Y$ restricts to the divisor line on any $Y_k$ with

$$
k\ge m_{\max}(2\mu+1)-1.
$$

The paper takes $\mu>b+1$. Keeping the [band volume in the estimate](Bridges/BandInequalities.lean) allows $\mu=\lceil b+1\rceil$, [saving two times the largest multiplicity](Bridges/EdgeOrder.lean) when $b$ is a positive integer. The bound follows from the [exact exponent in (4.6)](Bridges/WeilCofinal.lean). It need not be the first failed order. [LineObstruction](Bridges/LineObstruction.lean) uses a fixed generator on $Y$ and allows an independent choice of lift at each order.

---

Version reference · SHA-256 of the v7 TeX source  
`6257feb9b25a064cedfb42a527e6c77a125d166d20b0f04e2d65920fcc79a1fa`
