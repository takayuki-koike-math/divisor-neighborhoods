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

[TracePoissonV7](TracePoissonV7.lean) formalizes Lemma 2.1 with zero extensions of test functions and their differentials. A regular superlevel gives a larger smooth domain. Its Poincaré bound passes to the closure of the test pairs. The gradient has closed range there, and Riesz representation gives a unique weak solution. `Trace.lemma_2_1_integral` states the test identity as an integral. `Trace.theorem_1_1_of_poisson` uses interior regularity and the smooth trace of the initial curvature to produce the solution used in the proof.

[TraceStokesV7](TraceStokesV7.lean) realizes $A=i\Theta_{h_0}/(2\pi)$ as a closed form in the ANNS calculus. Write $v=A\wedge\omega^{n-2}$. Testing the current equation (2.8) against $v$ kills the logarithm term because $dd^c v=0$. For the second equation, $d^c u\wedge v$ is a compactly supported primitive. `Trace.wedge_integral` computes the top coefficient by the matrix identity of (2.2). `Trace.equation_2_9` restores the factorial and curvature normalization and gives both inputs to the earlier proof.

[TraceLogV7](TraceLogV7.lean) sets the logarithm of the squared norm to $-\infty$ on the support. Local unit frames and the ANNS disc criterion give plurisubharmonicity there, including discs contained in the support. Off the support the logarithm is locally the real part of a holomorphic function.

[TraceConclusionV7](TraceConclusionV7.lean) combines these steps in `Trace.theorem_1_1_of_currents`. Its $q$ is the divisor current applied to $v$, divided by $(n-2)!$. The current pairings, (2.8), and their geometric interpretation remain inputs. So do the identification of the volume, gradients and $L^2$ pairings with the geometric data, the smooth-domain Poincaré estimate, interior and boundary regularity, and the local Dirichlet data. In particular the weighted boundary Stokes identity with Levi sign and the cancellation of partition errors are separate from the compact Stokes calculation in (2.9).

[TraceSmoothV7](TraceSmoothV7.lean) expresses the curvature trace in a fixed chart as a quotient of smooth top coefficients. The volume coefficient is nonzero at the center. This proves smoothness without choosing smoothly varying unitary coframes. The mixed integral now follows from the scalar trace and tensor inner product in $L^2$.

[TracePartitionV7](TracePartitionV7.lean) constructs the smooth partition on a neighborhood of the closure from the finite open cover in Lemma 2.2. It differentiates the sum to obtain $\sum_j dd^c\varphi_j=0$ on the domain. Multiplication by $\sqrt{\varphi_j}$ on scalar $L^2$ is symmetric and the squares sum to the identity. On the ambient space one index handles the complement of the domain, where all zero extensions vanish.

[TraceBoundaryV7](TraceBoundaryV7.lean) uses the zero boundary values and a regular defining function $r$ to obtain $du=a\,dr$ and the tangential second derivative identity. The coefficient in the boundary calculation acquires the nonnegative factor $a^2$. This gives the sign from the Levi form on complex tangent vectors. The weighted integration by parts, (2.4), and the density and test steps for the exhaustion are proved with the boundary Stokes and local solution data specified in the file.

[TraceKahlerV7](TraceKahlerV7.lean) combines the preceding steps in `Trace.theorem_1_1_of_kahler`. It constructs the metric, the model of forms and the closed curvature representative from a Kähler form and real volume charts. Compactness gives a finite measure on the domain. The proof uses the matching of the localized right hand sides on the nonzero set of each weight and constructs the local Dirichlet data from smooth approximants. The geometric realization of the Hilbert spaces and distributions, the tensor inner product and trace, the finite cover by suitable coordinate neighborhoods, the smooth-domain Poincaré estimate and regularity theorems remain inputs. The boundary charts must still realize Stokes with the stated densities. The current equation (2.8), its interpretation as the divisor pairing, the smooth approximation data, the tests and the continuous error form are also external.

## Theorem 1.2

[Gamma](../DivisorNeighborhoods/Gamma.lean) proves `Gamma.lemma_3_1`. The normal expression for $\Phi$ identifies the full high level in the specified tubular neighborhood with the image of the unit circle bundle at one radius. The disk image and its closure give the required domains and compactness. In the moving fibers, local homeomorphisms transfer the topological conditions, and compactness controls the tube size.

[GammaV7](GammaV7.lean) proves that $c-\Phi$ is a regular defining function and has negative Levi form on nonzero complex tangent vectors. `Gamma.theorem_1_2_v7` uses this calculation at finite type, then the open dense sets and the Baire argument.

[GammaStabilityV7](GammaStabilityV7.lean) proves `Gamma.strongBoundary_persists` for the pulled-back defining functions. Continuity of the first derivatives and Levi evaluations in moving frames controls each direction. Compactness of the unit sphere and then of the frontier gives a uniform neighborhood of the parameter. `Gamma.theorem_1_2_of_smooth_motion` uses this result in Lemma 3.1. It still takes the local fiber identifications, continuity of the derivative and Levi data, and correspondence of the curves.

[GammaNormalV7](GammaNormalV7.lean) starts with ordinary tubular coordinates and Ueda's local expression for the potential in Lemma 3.1. The inverse power $\Phi^{-1/\ell}$ extends smoothly and has positive second derivative in the normal direction. Compactness gives a common interval of increase. Inverting on the rays gives the normalized radius and its differentiability off the curve in a smaller tube. `Gamma.theorem_1_2_of_tubular_potential` uses exactly the properties needed for connectedness and boundary regularity. A full diffeomorphism with the circle bundle is not proved. The tubular chart, transverse rays, continuity of the second radial derivatives, Ueda's potential with its local expression and strict positivity, the suspension, its holonomy and the cited classification results are inputs.

[GammaMotionV7](GammaMotionV7.lean) derives continuity of the radial second derivatives from jointly smooth coordinates. It uses the compact family of closed tubes to rescale the squared norm by one constant, preserve the zero sets and obtain compact unit sublevels. Joint smoothness in charts for both directions of the local identifications gives the required continuity of differentials and Levi evaluations. `Gamma.theorem_1_2_of_joint_transport` still requires the family, local identifications preserving the curves, ordinary tubular charts with transverse rays, Ueda's potential, the holonomy interpretation and the cited results.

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

[CurveInputV7](CurveInputV7.lean) proves that the exponent set is independent of the reference metric. A generating section lifts at order zero, and failure persists at larger orders. This locates the first failed lift in the finite case. `VersionSeven.theorem_1_3_2_from_flat_v7` obtains a generator from the isomorphism on the reduced curve, constructs a reference metric and uses the distance of the given Riemannian metric. The two cited Ueda results are used only at that first failure and only on punctured neighborhoods. The flat extension and its isomorphism, the Kähler neighborhood, the continuous Riemannian metric, smooth reduced equations and the cited identification with classical Ueda type remain external.

[CurveGeometryV7](CurveGeometryV7.lean) starts from the ANNS complex submanifold condition and multiplicity one. A transverse coordinate vanishes on the curve. By (4.6) it is locally divisible by the chosen equation of the reduced divisor, so that equation has nonzero differential. A partition of unity supplies a smooth Riemannian metric on the ambient surface. `VersionSeven.theorem_1_3_2_submanifold_v7` works with the fixed flat extension of v7. `VersionSeven.theorem_1_3_2_of_retraction_v7` constructs the extension from the given unitary transitions on the curve using the retraction in lines 288–296. Its continuity is only needed on a neighborhood. This step uses the cocycle pullback operations from the Ueda project. The existence of the retraction, the bundle isomorphism on the curve, a Kähler neighborhood, the two cited growth results and the comparison with classical Ueda type remain inputs.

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
