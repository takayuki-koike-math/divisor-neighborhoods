# Manifold proofs for version 7

All names below are relative to `DivisorNeighborhoods`. [Audit.lean](Audit.lean) imports the statements below and the calculations in the ANNS exterior algebra.

## Theorem 1.1

[Trace](../DivisorNeighborhoods/Trace.lean) models the local equations of Lemmas 2.2 and 2.3 on nested zero extensions. `Trace.DirichletExhaustion.toSmooth` uses Riesz representation, proves strong convergence in the Dirichlet space and of the traces in $L^2$, and extracts a weakly convergent subsequence of Hessians. It uses test pairings to identify the weighted limit. Only the right hand side needs to be approximable by the local trace spaces.

[TraceMetricV7](TraceMetricV7.lean) constructs $h=e^f h_0$ and proves (2.10) on the whole domain, including the divisor. In the normalization $i\Theta/(2\pi)$ the correction subtracts $dd^c f$. `Trace.basis_of_dirichlet_exhaustions` proves $q\leq 0$, with equality exactly when this corrected metric has zero curvature. In that case [TraceV7](TraceV7.lean) uses regular sublevels of the squared length of the canonical section. It identifies the frontier of the chosen connected component locally with the level and proves smoothness and Levi flatness.

[TraceLocalV7](TraceLocalV7.lean) starts with the distributional Hessian. The localized limits determine its weighted pieces. Summing them using the partition gives a global $L^2$ representative and yields the nonnegative integrated square in `Trace.lemma_2_2_v7`. The trace equation is recovered from the weighted equations. For an increasing measurable exhaustion, `Trace.LocalDirichlet.of_exhaustion` uses the indicator formula for the trace to derive the projection and approximation properties in $L^2$.

[TraceFlatV7](TraceFlatV7.lean) uses the Poincaré lemma on a coordinate ball to integrate the conjugate differential of a weight with zero $dd^c$. A holomorphic function with that real part gives a unit length frame. The maximum modulus principle makes each transition locally constant. The resulting transitions define a `Ueda.Flat.Cocycle`. Conversely, the unitary frames give a smooth metric of zero curvature.

[TraceEqualityV7](TraceEqualityV7.lean) contains two entry points.

- `Trace.initial_metric` constructs a smooth reference metric, then uses a cutoff to make the canonical section have unit length outside a compact neighborhood of the support. The curvature vanishes there.
- `Trace.theorem_1_1_v7` proves the sign, the equivalence between equality and unitary flatness, the zero curvature criterion for the corrected metric and the Levi-flat basis. It takes a reference metric with the identities (2.9). For the converse it uses the second identity for smooth test functions as stated in v7. The logarithm of the ratio to a flat metric is such a function. The earlier one-way argument required the mixed identity only for the Poisson solution.

The geometric construction of the Hilbert spaces, distributions, tests, partition operators and smooth exhaustions remains to be supplied. The hypotheses also include boundary regularity, the Stokes identities with Levi sign, cancellation of partition errors, a smooth Poisson solution with the local trace equations and (2.9). The identification of the intersection number by currents, Poincaré–Lelong and the plurisubharmonicity assertion across the divisor remain open in this formalization.

## Theorem 1.2

[Gamma](../DivisorNeighborhoods/Gamma.lean) proves `Gamma.lemma_3_1`. The normal expression for $\Phi$ identifies the full high level in the specified tubular neighborhood with the image of the unit circle bundle at one radius. The disk image and its closure give the required domains and compactness. In the moving fibers, local homeomorphisms transfer the topological conditions, and compactness controls the tube size.

[GammaV7](GammaV7.lean) proves that $c-\Phi$ is a regular defining function and has negative Levi form on nonzero complex tangent vectors. `Gamma.theorem_1_2_v7` uses this calculation at finite type, then the open dense sets and the Baire argument.

[GammaStabilityV7](GammaStabilityV7.lean) proves `Gamma.strongBoundary_persists` for the pulled-back defining functions. Continuity of the first derivatives and Levi evaluations in moving frames controls each direction. Compactness of the unit sphere and then of the frontier gives a uniform neighborhood of the parameter. `Gamma.theorem_1_2_of_smooth_motion` uses this result in Lemma 3.1. It still takes the local fiber identifications, continuity of the derivative and Levi data, and correspondence of the curves. The suspension, the holonomy interpretation, the potential with normalized radial coordinates and differentiability along punctured rays, and the cited Ueda and Koike–Ogawa implications are inputs.

## Theorem 1.3(1)

[ProofV7Statement.lean](ProofV7Statement.lean) states `VersionSeven.theorem_1_3_1_v7`. The data include a complex manifold of dimension at least two, an effective nonzero divisor $D$ with compact connected support $Y$, a Kähler neighborhood of $Y$, the flat extension on an open cover and a fixed generator $\tau_0$ of the comparison line on $Y$. The argument in Lean starts with the choice of flat extension made in §4.

The function $\Phi$ is smooth and plurisubharmonic on $U\setminus Y$, tends to infinity at $Y$, has complex Hessian of rank at least two and satisfies the upper growth estimate for the norm of the canonical section of $[D]$. The smooth reference metric enters through that norm. The positive exponent $b$ of the paper is called `β` in Lean.

The conclusion is that for some $m\ge 1$ no generating section on $Y_m$ restricts to $\tau_0$. The comparison line and restriction map occur explicitly in [OpenCriterion.lean](OpenCriterion.lean). In the contradiction argument, infinite type supplies a lift at each order. Lifts at different orders need only restrict to the prescribed section on $Y$.

### Proof in manuscript order

- **Equation (4.6) and Lemma 4.1.** [WeilCofinal](WeilCofinal.lean) gives the inclusions of powers of ideals. In [OpenCriterion](OpenCriterion.lean), `VersionSeven.lemma_4_1_v7` takes $q=2\mu+1$ and restricts the chosen section to $qD$ via [LineDivisor](LineDivisor.lean). [ThickAdapted](ThickAdapted.lean) and [ThickMetric](ThickMetric.lean) pass to adapted frames and construct the corrected metric. The primitive identity holds near $Y$. The two bounds of (4.5) concern the same metric.
- **Lemma 4.2.** [OpenVanishing](OpenVanishing.lean) applies [`VersionSeven.lemma_4_2`](Lemma42.lean) with $\mu>b+1$. The two truncations have distinct roles. The lower truncation makes the function zero near the outer boundary. The cutoff involving the logarithmic weight controls the integral near the divisor.
- **Equations (4.3) and (4.17).** [Equation43](Equation43.lean) gives the boundary formula. [Equation417](Equation417.lean) uses the mass estimate to get zero. [LectureLimit](LectureLimit.lean) records the two limits in the ANNS formulation. Equality of the limits alone allows infinite mass.
- **Rank and regular levels.** [OpenLevels](OpenLevels.lean) passes from the estimates to the rank bound and to the tangential Levi form on high regular levels. In [OpenCriterion](OpenCriterion.lean), `VersionSeven.rank_and_levels` chooses an integer $\mu>b+1$. [ProofV7Puncture](ProofV7Puncture.lean) transports the hypotheses from the punctured open submanifold. The rank bound contradicts the hypothesis of Theorem 1.3(1). The regular level conclusion is recorded as `VersionSeven.corollary_4_3_v7`.

## Theorem 1.3(2)

[GrowthV7](GrowthV7.lean) defines `comparisonType` by the first failed lift of the prescribed generator, using the restriction maps from part (1). Each potential in `curveExponents` lives on its own punctured open neighborhood. In the infinite case `curveExponents_empty` applies part (1) directly. It needs neither distance comparison nor Ueda's finite type estimates.

[DistanceV7](DistanceV7.lean) compares $r_Y$ with the actual distance to $Y$ by coordinate projection, nearest points and compactness. It assumes adapted charts with the local equation as the second coordinate and local bi-Lipschitz bounds for the ambient distance. `VersionSeven.theorem_1_3_2_v7` combines this comparison with the intermediate exponent argument of [Order](../DivisorNeighborhoods/Order.lean). Its conclusion is the infimum formula for `comparisonType`. It retains the Kähler neighborhood, flat extension and generator from part (1), along with Ueda's existence and constancy results in the finite case. The interpretation of the first failed order as the usual Ueda type uses the identification cited in v7, lines 319–324.

[CurveChartsV7](CurveChartsV7.lean) supplies the chart hypotheses of the preceding step. `Equations.SmoothReduced` asks for a local equation with nonzero differential at each point of the curve. Completing this differential to an isomorphism and applying the inverse function theorem gives coordinates with that equation as the second coordinate. `Equations.chartDistance_of_riemannian` derives local distance estimates from the Riemannian length metric. The combined statement `VersionSeven.theorem_1_3_2_smooth_v7` requires the smooth reduced equation and the Riemannian structure in place of the adapted charts and Lipschitz estimates. The two finite type growth results and the comparison with classical Ueda type have the same status as above.

## Coefficients and integrals

[LectureMatrix](LectureMatrix.lean) derives the mixed coefficient from the determinant in the ANNS algebra. Relative to $\omega^n/n!$, for relative matrices $P,Q$ the coefficient of the mixed product with $\omega^{n-2}/(n-2)!$ is

$$
\operatorname{tr}(P)\operatorname{tr}(Q)-\operatorname{tr}(PQ).
$$

[LectureIdentity](LectureIdentity.lean) specializes the calculation to (2.2). [LectureTraceIntegral](LectureTraceIntegral.lean) identifies the chart density with the intrinsic integrand, keeping the real volume normalization separate from the divided powers. [LectureFirstTransfer](LectureFirstTransfer.lean) treats the first transfer before the total mass is known to be finite. [Geometric](Geometric.lean) constructs the local form data of [Reduction](Reduction.lean). The statement of Theorem 1.3(1) requires no `LocalForms` argument.

## Reproduce the optional build

Use Lean `v4.37.0-rc1`, Python 3.10 or newer and Linux or WSL. Both input trees are read only. The ANNS repository includes all the required Oka modules. This repository contains no copies of the external sources.

| Flag | Input | Imported modules |
| --- | --- | ---: |
| `--anns` | [ANNS v0.60.0](https://github.com/takayuki-koike-math/anns-lean/tree/c6c6ddde3e0459504fa86a7c6a89aad15d188898), including `ANNS/ChapterIII` and [Oka](https://github.com/takayuki-koike-math/anns-lean/tree/c6c6ddde3e0459504fa86a7c6a89aad15d188898/Oka) | 425 + 649 from Chapter III + 974 from Oka |
| `--ueda` | [Ueda round 84](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/tree/0409621b26163ebdd4a39d6f710a0d99fa247510), containing `LeanProjects` | 177 + 31 from SiegelMajorant |

Run from the repository root. Replace the two example input paths with the directories containing the exact revisions linked above. Choose an unused destination outside every input tree.

```sh
python3 Bridges/prepare.py \
  --anns /sources/anns-lean \
  --ueda /sources/ueda-type-linearization-for-singular-curves \
  --dest "$HOME/v7-verification"
cd "$HOME/v7-verification"
lake exe cache get
lake build DivisorNeighborhoods Bridges.Audit
lake env lean Audit.lean
lake env lean Bridges/Audit.lean
```

[prepare.py](prepare.py) follows imports, checks the five groups against [sources.json](sources.json) and stages copies in the new workspace. It never runs Lake in an input tree. The optional flags `--third` and `--oka` select separate roots for Chapter III and Oka, respectively. The imported modules must still match the verified sources. Each group hash covers sorted module names and UTF-8 source, with NUL separators, universal newlines, any initial BOM removed and trailing whitespace stripped. A mismatched snapshot stops preparation before the destination is created.

Inspect the types as well as the dependencies reported by the [core audit](../Audit.lean) and the [manifold audit](Audit.lean). The expected axiom sets are subsets of `propext`, `Classical.choice` and `Quot.sound`. Lake may replay linter warnings from upstream dependencies.
