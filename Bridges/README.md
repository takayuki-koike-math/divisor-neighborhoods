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

[TraceConclusionV7](TraceConclusionV7.lean) combines these steps in `Trace.theorem_1_1_of_currents`. Its $q$ is the divisor current applied to $v$, divided by $(n-2)!$. This intermediate theorem takes (2.8) on compact tests as an input.

[TraceSmoothV7](TraceSmoothV7.lean) expresses the curvature trace in a fixed chart as a quotient of smooth top coefficients. The volume coefficient is nonzero at the center. This proves smoothness without choosing smoothly varying unitary coframes. The mixed integral now follows from the scalar trace and tensor inner product in $L^2$.

[TracePartitionV7](TracePartitionV7.lean) constructs the smooth partition on a neighborhood of the closure from the finite open cover in Lemma 2.2. It differentiates the sum to obtain $\sum_j dd^c\varphi_j=0$ on the domain. Multiplication by $\sqrt{\varphi_j}$ on scalar $L^2$ is symmetric and the squares sum to the identity. On the ambient space one index handles the complement of the domain, where all zero extensions vanish.

[TraceBoundaryV7](TraceBoundaryV7.lean) uses the zero boundary values and a regular defining function $r$ to obtain $du=a\,dr$ and the tangential second derivative identity. The coefficient in the boundary calculation acquires the nonnegative factor $a^2$. This gives the sign from the Levi form on complex tangent vectors. The weighted integration by parts, (2.4), and the density and test steps for the exhaustion are proved with the boundary Stokes and local solution data specified in the file.

[TraceKahlerV7](TraceKahlerV7.lean) combines the preceding steps in `Trace.theorem_1_1_of_kahler`. It constructs the metric, the model of forms and the closed curvature representative from a Kähler form and real volume charts. Compactness gives a finite measure on the domain. The proof uses the matching of the localized right hand sides on the nonzero set of each weight and constructs the local Dirichlet data from smooth approximants.

[TraceCoverV7](TraceCoverV7.lean) uses the Oka project's `SteinManifold` condition. The coordinate functions bound a compact set's hull in a smaller closed polydisc. Intersecting the two compact hull bounds shows that shrinking the given boundary neighborhoods preserves the Stein property of their intersections with $\Omega$. Compactness then gives the finite cover of Lemma 2.2, a partition and cutoffs equal to one near the supports of the individual weights.

[TraceCutoffV7](TraceCutoffV7.lean) extends multiplication by $\chi$ from smooth tests to the Dirichlet graph. Given the multiplier operators and the product and divergence identities on smooth tests, it derives the weak equation with source $F=\chi\Delta f+2\langle d\chi,df\rangle+f\Delta\chi$. It restricts $F/(4\pi)$ to the local domain, extends it by zero and proves agreement on the nonzero set of the weight.

[TraceExhaustionV7](TraceExhaustionV7.lean) takes the strictly plurisubharmonic exhaustion supplied by Demailly I (6.18). It chooses regular levels, identifies the boundary and proves compact containment. The local energy subspaces are closures of test gradients. The local Poincaré bound and the continuous load follow from the smooth-domain estimate. The error integral defines a continuous bilinear form. The smooth estimates follow from boundary Stokes in charts and vanishing Dirichlet values.

[TraceCurrentV7](TraceCurrentV7.lean) uses Poincaré–Lelong for the local holomorphic equations with their multiplicities. It transfers the smooth metric term by Stokes and decomposes each compact test into a finite sum to prove (2.8). The initial logarithm has compact support. For a flat metric the proof of $dd^c v=T_D$ needs only compactness of the test support. The locally integrable representative agrees almost everywhere with the extended logarithm.

[TraceLogMeasureV7](TraceLogMeasureV7.lean) applies ANNS III.2.89 and III.2.82 in a complex chart. The nonzero germ condition excludes identically polar neighborhoods. Real coordinate changes and continuous truncations transfer the result to the Kähler volume. Thus the support has measure zero and the logarithm of the squared modulus of each local equation is integrable on compact subsets. This works with multiplicities and singular support.

[TracePoincareLelongV7](TracePoincareLelongV7.lean) applies ANNS III.2.99 to the integration current of the principal Weil divisor in each frame. The Cartier condition supplies a nonzero value on each connected component. The proof evaluates the chart formula on horizontal tests, takes the real part and transfers the density from Lebesgue measure to the chosen volume. The factor 2 in the horizontal action cancels the 2 from the normalization $i/(2\pi)$. Summation and the preceding measure argument give all three fields of `LocalPL` in `Trace.PL.localPL`.

[TraceDivisorV7](TraceDivisorV7.lean) lifts the ANNS atlas to each trivializing open and turns its actual equation into a section of the structure sheaf. Given a smooth test decomposition and integration sources for the components with nonzero multiplicity, `Trace.PL.divisor` constructs an additive action on the ambient forms. The local weight calculation in (2.8) identifies this action with each local ANNS divisor integral on compact tests. `Trace.PL.unique_on_compact` proves independence of the construction there. The extension to noncompact tests carries no uniqueness assertion.

[TraceMultipliersV7](TraceMultipliersV7.lean) realizes the test gradient in a measurable frame. The pointwise metric pairing and compact Stokes on the ambient manifold yield Green's formula with the factor $4\pi$. The three bounded operators of Lemma 2.3 act by $\chi$ on fields, by $v\mapsto v\nabla\chi$ and by $v\mapsto v\Delta_\omega\chi$. The proof computes the adjoint of the second operator, proves the product rule and applies Green's formula to a product of tests. The weak cutoff equation then uses the closure argument in [TraceCutoffV7](TraceCutoffV7.lean).

[TraceChartFormsV7](TraceChartFormsV7.lean) derives the single-chart identity in (2.8). Wedge a chart form on the left by $dz_i\wedge d\bar z_j$ and take its ANNS density. Multiplication by $2^n i/(2\pi)$ gives the complementary scalar coefficient. Applying the ANNS formula for $dd^c$ to simple tensors and summing gives the mixed derivatives. Only the full exterior word contributes to the top degree. Normalizing against $\omega^n/n!$ gives the real volume density $2^n\det A$ for the chart matrix $A$. Its positivity and continuity follow from positive definiteness and the smooth chart form of $\omega^n$. The proof also checks compact support before treating the coefficients as ANNS test functions.

[TraceMixedV7](TraceMixedV7.lean) starts with the coefficient of $dd^c$ on compact tests supported in one complex chart. Polarization and the directional splittings in ANNS convert the mixed derivatives to horizontal tests. The scalar multiples of the tests absorb the Haar factors. A positive chart density gives the reverse absolute continuity needed to transfer the identity. A partition of unity on the compact support then gives `PL.Display`. The integration sources may be supplied component by component or obtained from the desingularization input of ANNS via `PL.TestData.of_resolution`.

[TraceEnergyV7](TraceEnergyV7.lean) takes the closure of the gradients of compactly supported smooth tests in each $\Omega\cap V_j$. The spaces can differ with $j$. The gradient of the cutoff solution belongs to this closure and agrees with the original weak gradient almost everywhere on the support of the weight. [TraceErrorV7](TraceErrorV7.lean) uses the inverse frame and the ANNS exterior algebra to form the coefficient of
$dv\wedge d^cw\wedge dd^c\varphi_j\wedge\omega^{n-2}/(n-2)!$
relative to the Kähler volume. The corresponding operators are extended by zero outside $\Omega$. The proof identifies the limiting error with the integral for the original gradient and sums it to zero using $\sum_j dd^c\varphi_j=0$ on $\Omega$.

[TraceBoundsV7](TraceBoundsV7.lean) proves the bounds used at line 624 of v7. Compactly supported smooth tests can realize a prescribed basis of gradients at a point. Their Gram matrix and their pairings with the error operator are continuous by the metric identity and the top coefficient formula. Invert the Gram matrix near the point, use the measurable frame there, and pass to a finite cover of the compact closure. This gives measurability and a uniform bound for each error operator.

[TraceSteinV7](TraceSteinV7.lean) glues local smooth representatives of the weak solution on a countable subcover by a smooth partition of unity. `Trace.theorem_1_1_of_local_pseudoconvexity` uses the constructions above for the sign, the equality criterion, a Levi-flat basis in the equality case, and the assertions for every smooth flat metric. The following inputs remain.

- `PL.FormData` requires ANNS coordinates for forms respecting $d$ and $d^c$, their pointwise relation to the manifold forms by tangent pullback, the positive Hermitian matrix for $\omega$, the measurable chart and its volume law, and ANNS integration sources for the components of nonzero multiplicity.
- The ambient volume and calculus and a measurable fiberwise bijective frame realizing the pointwise gradient pairing. The tensor space, the trace and its compatibility with weights, the geometric pairing, the curvature lift and the distributional identifications remain explicit.
- The smooth-domain Poincaré estimate, local interior regularity, boundary regularity, existence of a smooth strictly plurisubharmonic exhaustion on Stein opens, and the Stokes formulas and test identifications for smooth approximants. The regular domains themselves are constructed in Lean.

## Theorem 1.2

[Gamma](../DivisorNeighborhoods/Gamma.lean) proves `Gamma.lemma_3_1`. The normal expression for $\Phi$ identifies the full high level in the specified tubular neighborhood with the image of the unit circle bundle at one radius. The disk image and its closure give the required domains and compactness. In the moving fibers, local homeomorphisms transfer the topological conditions, and compactness controls the tube size.

[GammaV7](GammaV7.lean) proves that $c-\Phi$ is a regular defining function and has negative Levi form on nonzero complex tangent vectors. `Gamma.theorem_1_2_v7` uses this calculation at finite type, then the open dense sets and the Baire argument.

[GammaStabilityV7](GammaStabilityV7.lean) proves `Gamma.strongBoundary_persists` for the pulled-back defining functions. Continuity of the first derivatives and Levi evaluations in moving frames controls each direction. Compactness of the unit sphere and then of the frontier gives a uniform neighborhood of the parameter. `Gamma.theorem_1_2_of_smooth_motion` uses this result in Lemma 3.1. It still takes the local fiber identifications, continuity of the derivative and Levi data, and correspondence of the curves.

[GammaNormalV7](GammaNormalV7.lean) starts with ordinary tubular coordinates and Ueda's local expression for the potential in Lemma 3.1. The inverse power $\Phi^{-1/\ell}$ extends smoothly and has positive second derivative in the normal direction. Compactness gives a common interval of increase. Inverting on the rays gives the normalized radius and its differentiability off the curve in a smaller tube. `Gamma.theorem_1_2_of_tubular_potential` uses exactly the properties needed for connectedness and boundary regularity. A full diffeomorphism with the circle bundle is not proved. The tubular chart, transverse rays, continuity of the second radial derivatives, Ueda's potential with its local expression and strict positivity, the suspension, its holonomy and the cited classification results are inputs.

[GammaMotionV7](GammaMotionV7.lean) derives continuity of the radial second derivatives from jointly smooth coordinates. It uses the compact family of closed tubes to rescale the squared norm by one constant, preserve the zero sets and obtain compact unit sublevels. Joint smoothness in charts for both directions of the local identifications gives the required continuity of differentials and Levi evaluations. The resulting statement is `Gamma.theorem_1_2_of_joint_transport`.

[GammaFamilyV7](GammaFamilyV7.lean) proves `Gamma.theorem_1_2_of_suspension_data`. The square lattice quotient gives compactness and connectedness of the curve. Unitary bundle charts identify the unit normal fibers with circles and give an open projection and a compact circle bundle. Restriction to an open disk bundle gives a connected noncompact surface. Uniform shrinking and transversality put the local formulas on Ueda's finite cover into the form used in Lemma 3.1.

For multipliers $1,\lambda$, `Gamma.torsionNormal_iff` tests a nowhere vanishing holomorphic section of a tensor power on the universal cover. Its norm is periodic, so Liouville's theorem gives the root-of-unity criterion. The suspension, the identification of the actual normal bundle with these multipliers and its degree, tubular coordinates, smooth transport and its inverse, Ueda's local expressions and strict positivity, and the cited holonomy and classification implications remain inputs.

[GammaSuspensionV7](GammaSuspensionV7.lean) gives `Gamma.theorem_1_2_of_family_tube`. Local closed disks over the square elliptic curve times the parameter circle give compactness of the family, the outer boundary and the fibers of the closed tube. The interior fibers are connected and noncompact. The divisor on the threefold supplies a smooth metric and its squared section norm. Compactness gives one rescaling for the family. Submersion charts and smooth local identifications in both directions give moving coordinates. Local preservation of the divisor gives equality of the corresponding curves. At finite type, the local expressions for Ueda's potential give a finite cover after shrinking. Inputs still include the suspension and its disk charts, identification of the normal bundle and its degree, local flow data, normal coordinates near the curve at finite type, Ueda's potential and the cited classification results.

[GammaHolonomyV7](GammaHolonomyV7.lean) implements the flow argument of Lemma 3.1 in lines 929–933. Differentiating the inverse submersion charts lifts each real parameter direction. The same partition of unity on the threefold and its restriction to the divisor preserve tangency. ANNS I.8 supplies the local flows. Their parameter translations, the inverse maps in reverse order and preservation of the curve give the local fiber identifications near compact sets. `Gamma.theorem_1_2_of_tangent_lifts` still takes the simultaneous submersion charts and the charts of the open tubes in the fibers. The suspension, normal data at finite type, Ueda's expressions and the classification inputs remain as above.

[GammaSubmersionV7](GammaSubmersionV7.lean) supplies both sets of charts to that argument. Local parameter sections on the divisor make the restricted projection submersive. ANNS III.2.7 completes the parameter and a normal equation to simultaneous coordinates. Away from the divisor only the parameter is prescribed. The holomorphic inverse function theorem in the two remaining coordinates supplies the open fiber charts. `Gamma.theorem_1_2_of_submersions` obtains local equations from the effective Weil divisor via `WeilFrames.choose`. It still takes the suspension family and its tube, a holomorphic submersion with the sections above, a smooth reduced divisor and holomorphic immersions onto the indicated open parts of the fibers. The normal tube, potential and classification inputs are unchanged.

[GammaProductV7](GammaProductV7.lean) constructs the complex atlas of the square torus by descent along lattice translations. The product description $\mathcal C\simeq E\times S$ gives the dimension and the local sections of the parameter projection. Slice coordinates on its levels and the embedding of the open tubes give the fiber atlases and holomorphic immersions. ANNS III.2.8(i) supplies the local quotients of defining equations of the smooth divisor. Cancellation on its dense complement gives the transition functions. `Gamma.theorem_1_2_of_product` uses this construction directly. The suspension with its holomorphic submersion, the product isomorphism over the parameter, the topological tube with the stated image, the normal tube at finite type and the cited analytic and classification results remain inputs.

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

[CurveInputV7](CurveInputV7.lean) proves that the exponent set is independent of the reference metric. A generating section lifts at order zero, and failure persists at larger orders. This locates the first failed lift in the finite case. `VersionSeven.theorem_1_3_2_from_flat_v7` obtains a generator from the isomorphism on the reduced curve, constructs a reference metric and uses the distance of the given Riemannian metric. The two cited Ueda results are used only at that first failure and only on punctured neighborhoods.

[CurveGeometryV7](CurveGeometryV7.lean) starts from the ANNS complex submanifold condition and multiplicity one. A transverse coordinate vanishes on the curve. By (4.6) it is locally divisible by the chosen equation of the reduced divisor, so that equation has nonzero differential. A partition of unity supplies a smooth Riemannian metric on the ambient surface. `VersionSeven.theorem_1_3_2_submanifold_v7` works with the fixed flat extension of v7. `VersionSeven.theorem_1_3_2_of_retraction_v7` constructs the extension from the given unitary transitions on the curve using the retraction in lines 288–296. Its continuity is only needed on a neighborhood. This step uses the cocycle pullback operations from the Ueda project.

[CurveTypeV7](CurveTypeV7.lean) proves `VersionSeven.theorem_1_3_2_curve_v7`. In the ANNS III.2.7 charts, local cutoffs shrink transverse coordinates to zero near each chosen point while fixing the curve. A finite composition gives the continuous retraction needed for pullback. The proof does not require a deformation homotopy. The given locally constant unitary transitions on the curve extend to a neighborhood with the same indices. ANNS III.2.8(ii) extends the local frame coefficients and gives the restriction isomorphism on $Y_0$. This supplies a comparison generator.

`VersionSeven.curveType_iff_lifts` expresses the comparison type by the orders admitting lifts of that generator. Its identification with classical Ueda type still uses the comparison cited in v7. The two growth results of Ueda are needed only at positive finite type. A flat structure on the restricted divisor bundle and a Kähler neighborhood remain inputs.

[CurveFlatV7](CurveFlatV7.lean) treats lines 319–324 with the fixed unitary transitions and generator of v7. Write $u_i=w_i/a_i$ for the defining functions with holomorphic units normalized by that generator. The order condition $t_{ij}u_j-u_i\in\mathcal I_Y^{m+2}$ is equivalent to lifting the generator to $Y_m$. Both directions use the reduced ideal equality in (4.6). Representatives may be chosen separately at each order. The supremum of the attainable positive orders equals the first failed lift, including the infinite case.

`VersionSeven.theorem_1_3_2_system_v7` uses this comparison directly. It takes the flat structure on the curve and a Kähler neighborhood as in v7. The two cited Ueda results are inputs at positive finite type, stated for the normalized defining systems above. The proof makes no comparison with other definitions via obstruction classes.

[CurveUedaV7](CurveUedaV7.lean) removes the normalization from the input defining systems. For the fixed flat structure, `CurveEquations.PointOrder` uses a single local equation divided by a holomorphic unit near each point of the curve. The overlap error is divisible by the required power with holomorphic quotient. Locally constant transitions transport the choices to the other frames. On the compact connected curve the ratio to a prescribed generator is holomorphic and nowhere zero. ANNS III.2.8(ii), the analytic pullback in Oka and the maximum principle give a single nonzero rescaling, preserving the order.

`VersionSeven.uedaOrder_iff_lift` identifies order $m+1$ with lifting to $Y_m$. In `VersionSeven.theorem_1_3_2_ueda_v7`, the same type computes the first failure for every generator. For finite type $k+1$ the two cited results of Ueda are still needed, now only under existence at order $k+1$ and failure at $k+2$. The growth formula uses these inputs for the given flat transitions.

[CurveLocalDataV7](CurveLocalDataV7.lean) starts with holomorphic frames whose changes have modulus one on the curve. ANNS III.2.8(ii) and the maximum modulus principle give the locally constant transitions of the fixed flat structure. `VersionSeven.theorem_1_3_2_local_data_v7` uses the same order comparison. For Ueda's existence result, compactness gives uniform bounds from local comparison constants. For the constancy result, the curve has empty interior, so the constants agree on overlapping neighborhoods meeting the curve. Connectedness then gives one constant near the curve. Both cited results still concern functions defined on a punctured neighborhood of the entire curve. Only the bounds and the constancy conclusion are taken locally along it.

[CurveComparisonV7](CurveComparisonV7.lean) uses the fixed transitions on the curve and transverse holomorphic defining equations on a finite cover. Equation (4.6) and the nonvanishing differential show that the local factors are units. Compactness gives a finite cover. `VersionSeven.uedaOrder_iff_transverseOrder` identifies this description with the order in the preceding comparison. `VersionSeven.theorem_1_3_2_fixed_v7` keeps the given flat extension and generator and relates order $m+1$ to the lift to $Y_m$. `VersionSeven.theorem_1_3_2_transverse_v7` also covers the construction from the curve data. The two finite-type growth results of Ueda are still cited in their local form.

## Coefficients and integrals

[LectureMatrix](LectureMatrix.lean) derives the mixed coefficient from the determinant in the ANNS algebra. Relative to $\omega^n/n!$, for relative matrices $P,Q$ the coefficient of the mixed product with $\omega^{n-2}/(n-2)!$ is

$$
\operatorname{tr}(P)\operatorname{tr}(Q)-\operatorname{tr}(PQ).
$$

[LectureIdentity](LectureIdentity.lean) specializes the calculation to (2.2). [LectureTraceIntegral](LectureTraceIntegral.lean) identifies the chart density with the intrinsic integrand, keeping the real volume normalization separate from the divided powers. [LectureFirstTransfer](LectureFirstTransfer.lean) treats the first transfer before the total mass is known to be finite. [Geometric](Geometric.lean) constructs the local form data of [Reduction](Reduction.lean). The statement of Theorem 1.3(1) requires no `LocalForms` argument.

## Reproduce the optional build

Use Lean `v4.37.0-rc1`, Python 3.10 or newer and Linux or WSL. The input trees are read only. The ANNS sources used here are the development snapshot for v0.62.0 containing `ANNS/ChapterIII/LelongPoincare.lean`. The v0.61.0 release lacks this module. [sources.json](sources.json) pins the imported files by content. This repository contains no copies of the external sources.

| Flag | Input | Imported modules |
| --- | --- | ---: |
| `--anns` | [ANNS](https://github.com/takayuki-koike-math/anns-lean) snapshot with III.2.99 as specified above | 630 + 1,263 from Chapter III |
| `--oka` | [Oka sources in ANNS v0.60.0](https://github.com/takayuki-koike-math/anns-lean/tree/c6c6ddde3e0459504fa86a7c6a89aad15d188898/Oka). Supply the directory containing `Oka`. | 974 |
| `--ueda` | [Ueda round 84](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/tree/0409621b26163ebdd4a39d6f710a0d99fa247510), containing `LeanProjects` | 177 + 31 from SiegelMajorant |

Run from the repository root with the matching source trees. The locally archived `v7-flows-verified-inputs` directory contains `ANNS`, `Oka` and `LeanProjects` together. When using that archive, point all three input flags to the same extracted directory. Choose an unused destination outside every input tree.

```sh
python3 Bridges/prepare.py \
  --anns /sources/anns-lean \
  --oka /sources/anns-lean-v0.60.0 \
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
