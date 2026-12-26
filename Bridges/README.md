# Manifold proofs

All project names below are relative to `DivisorNeighborhoods`. [Audit.lean](Audit.lean) checks the manifold arguments and the calculations in the ANNS exterior algebra. The [Theorem 1.2 audits](Normalized/README.md#verification) cover the suspension family and its application. See the [paper](https://arxiv.org/abs/2612.26812) for the numbering of the statements.

## Theorem 1.1

Start with [`Trace.theorem_1_1_v7_complete`](TraceGTProofV7.lean) and its conclusion `Trace.DegreeAndNeighborhoods`. The [boundary regularity argument](#boundary-regularity-in-lemma-23) closes the last implication in the earlier direct formulation.

### Consequences of Theorem 1.1

[AfterTheorem11](AfterTheorem11.lean) contains the three applications in the paragraph after the theorem.

* **Real first Chern class.** `Trace.q_zero_of_real_chern` proves $q_\omega(D)=0$ for every smooth reference metric when the real first Chern class of $[D]|_Y$ vanishes in constant-sheaf cohomology. [Compact restriction](TraceClassNear.lean) uses the comparison on neighborhoods in ANNS II.3.117. The [smooth change of frames](TraceFlatGauge.lean) comes from the flatness criterion and smooth classification in ANNS Chapter II. [Local primitives](TraceChernExact.lean) make the curvature exact near the support. [Ambient integration](TraceAmbientZero.lean) constructs the closed divisor current on an auxiliary relatively compact neighborhood and extends it to $X$. This argument uses no pseudoconvexity.
* **Ordinary singular cohomology.** `Trace.q_zero_of_singular_chern` starts from the real Chern class in $H^2_{\mathrm{sing}}(Y,\mathbb R)$ as in the paper. It applies to singular and reducible support and allows multiplicities. [TraceSupportComparison](TraceSupportComparison.lean) proves the required injectivity from the [comparison theorem in ANNS II.3.81](https://github.com/takayuki-koike-math/anns-lean/blob/v0.89.0/ANNS/ChapterII/SingularEdgeSheaf.lean#L63-L64). To check local contractibility, take the squared modulus of a local equation. The [gradient inequality in ANNS III.2.57](https://github.com/takayuki-koike-math/anns-lean/blob/v0.89.0/ANNS/ChapterIII/GradientGraphTheorem.lean#L58-L60) bounds [the length of each step](SupportDescent.lean). The [continuous limit](SupportLimit.lean) retracts a sufficiently small ball into the zero set and fixes the points of the zero set in that ball. The [inclusion of smaller neighborhoods](SupportLocalTopology.lean) thus factors through a contractible ball. No triangulation, resolution or global retraction is assumed.
* **Unitary flatness.** `Trace.unitary_and_levi_basis` starts with ANNS III.2.123 on the reduced support, including singular support. [Evaluation of frame changes](TraceUnitarySupport.lean) gives vanishing directly in sheaf cohomology. The conclusion gives unitary flatness on the original domain and a basis of neighborhoods with smooth Levi-flat boundary. Neither a comparison hypothesis nor a retraction is required.
* **Class $(\beta)$.** `Trace.classBeta_iff` concerns a compact connected smooth reduced curve in a Kähler surface with topologically trivial normal bundle. [Normal coordinates](BetaNormal.lean) identify this assumption with topological triviality of the restricted divisor line. [Flat frames](BetaOrder.lean) give defining systems of every order. [Small sublevels](BetaNeighborhood.lean) give a relatively compact connected locally pseudoconvex open neighborhood with nonempty exterior. The reverse implication uses the equality case of Theorem 1.1.

### Lemmas 2.3 and 2.2

[Dirichlet/Lemmas.lean](Dirichlet/Lemmas.lean) gives two entry points under the geometric assumptions of §2. The function is smooth on $\Omega$, belongs to $W^{1,2}_0$ and has $\Delta_\omega f\in L^2$. The [weak equation](Dirichlet/PoissonInput.lean) and the [boundary problems](Dirichlet/LocalProblems.lean) are derived. The proofs use only the domain and metric data, independently of the divisor.

* `Trace.lemma_2_3_of_kahler_form` takes $\varphi\in C_c^\infty(V,\mathbb R)$, $\varphi\geq0$. [Zero extension](Dirichlet/LocalTest.lean) and a [refinement of the weights](Dirichlet/WeightsInput.lean) allow the existing Stein sublevel argument to apply. For a constant $c>0$ with $c\varphi\leq 1$, each weight $\psi_j$ is split into $c\varphi\psi_j$ and $(1-c\varphi)\psi_j$. Summing the first group and dividing by $c$ recovers the test and its Levi form. The statement retains relative compactness of $V$ and the Stein condition on $\Omega\cap V$. The refinement supplies all the coordinate patches used in the proof.
* `Trace.lemma_2_2_of_kahler_form` sums the [local estimates](Dirichlet/RawLocal.lean) for the full partition. The error vanishes because $\sum_j dd^c\psi_j=0$ on $\Omega$.

[Results.lean](Dirichlet/Results.lean) spells out the two conclusions, including integrability of the densities. [Intrinsic.lean](Dirichlet/Intrinsic.lean) uses (2.2) to identify the exterior square. [FromWeak.lean](Dirichlet/FromWeak.lean) identifies the error with the integral of $df\wedge d^cf\wedge dd^c\varphi\wedge B_\omega$ by the [interior gradient identity](Dirichlet/SmoothGradient.lean).

### Proof of Theorem 1.1

[Trace](../DivisorNeighborhoods/Trace.lean) models the local equations of Lemmas 2.2 and 2.3 on nested zero extensions. `Trace.DirichletExhaustion.toSmooth` uses Riesz representation, proves strong convergence in the Dirichlet space and of the traces in $L^2$, and extracts a weakly convergent subsequence of Hessians. It uses test pairings to identify the weighted limit. Only the right hand side needs to be approximable by the local trace spaces.

[TraceMetricV7](TraceMetricV7.lean) constructs $h=e^f h_0$ and proves (2.10) on the whole domain, including the divisor. In the normalization $i\Theta/(2\pi)$ the correction subtracts $dd^c f$. `Trace.basis_of_dirichlet_exhaustions` proves $q\leq 0$, with equality exactly when this corrected metric has zero curvature. In that case [TraceV7](TraceV7.lean) uses regular sublevels of the squared length of the canonical section. It identifies the frontier of the chosen connected component locally with the level and proves smoothness and Levi flatness.

[TraceLocalV7](TraceLocalV7.lean) starts with the distributional Hessian. The localized limits determine its weighted pieces. Summing them using the partition gives a global $L^2$ representative and yields the nonnegative integrated square in `Trace.lemma_2_2_v7`. The trace equation is recovered from the weighted equations. For an increasing measurable exhaustion, `Trace.LocalDirichlet.of_exhaustion` uses the indicator formula for the trace to derive the projection and approximation properties in $L^2$.

[TraceFlatV7](TraceFlatV7.lean) uses the Poincaré lemma on a coordinate ball to integrate the conjugate differential of a weight with zero $dd^c$. A holomorphic function with that real part gives a unit length frame. The maximum modulus principle makes each transition locally constant. The resulting transitions define a `Ueda.Flat.Cocycle`. Conversely, the unitary frames give a smooth metric of zero curvature.

[TraceEqualityV7](TraceEqualityV7.lean) contains two entry points.

- `Trace.initial_metric` constructs a smooth reference metric, then uses a cutoff to make the canonical section have unit length outside a compact neighborhood of the support. The curvature vanishes there.
- `Trace.theorem_1_1_v7` proves the sign, the equivalence between equality and unitary flatness, the zero curvature criterion for the corrected metric and the Levi-flat basis. It takes a reference metric with the identities (2.9). For the converse it uses the second identity for smooth test functions as stated in the paper. The logarithm of the ratio to a flat metric is such a function. The earlier one-way argument required the mixed identity only for the Poisson solution.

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

[TraceExhaustionV7](TraceExhaustionV7.lean) uses the strictly plurisubharmonic exhaustion of Demailly I (6.18) constructed below. It chooses regular levels, identifies the boundary and proves compact containment. The local energy subspaces are closures of test gradients. The local Poincaré bound and the continuous load follow from the smooth-domain estimate. The error integral defines a continuous bilinear form. The smooth estimates follow from boundary Stokes in charts and vanishing Dirichlet values.

[TraceCurrentV7](TraceCurrentV7.lean) uses Poincaré–Lelong for the local holomorphic equations with their multiplicities. It transfers the smooth metric term by Stokes and decomposes each compact test into a finite sum to prove (2.8). The initial logarithm has compact support. For a flat metric the proof of $dd^c v=T_D$ needs only compactness of the test support. The locally integrable representative agrees almost everywhere with the extended logarithm.

[TraceLogMeasureV7](TraceLogMeasureV7.lean) applies ANNS III.2.89 and III.2.82 in a complex chart. The nonzero germ condition excludes identically polar neighborhoods. Real coordinate changes and continuous truncations transfer the result to the Kähler volume. Thus the support has measure zero and the logarithm of the squared modulus of each local equation is integrable on compact subsets. This works with multiplicities and singular support.

[TracePoincareLelongV7](TracePoincareLelongV7.lean) applies ANNS III.2.99 to the integration current of the principal Weil divisor in each frame. The Cartier condition supplies a nonzero value on each connected component. The proof evaluates the chart formula on horizontal tests, takes the real part and transfers the density from Lebesgue measure to the chosen volume. The factor 2 in the horizontal action cancels the 2 from the normalization $i/(2\pi)$. Summation and the preceding measure argument give all three fields of `LocalPL` in `Trace.PL.localPL`.

[TraceDivisorV7](TraceDivisorV7.lean) lifts the ANNS atlas to each trivializing open and turns its actual equation into a section of the structure sheaf. Given a smooth test decomposition, `Trace.PL.divisor` constructs an additive action on the ambient forms. The local weight calculation in (2.8) identifies this action with each local ANNS divisor integral on compact tests. `Trace.PL.unique_on_compact` proves independence of the construction there. The extension to noncompact tests carries no uniqueness assertion.

[TraceMultipliersV7](TraceMultipliersV7.lean) realizes the test gradient in a measurable frame. The pointwise metric pairing and compact Stokes on the ambient manifold yield Green's formula with the factor $4\pi$. The three bounded operators of Lemma 2.3 act by $\chi$ on fields, by $v\mapsto v\nabla\chi$ and by $v\mapsto v\Delta_\omega\chi$. The proof computes the adjoint of the second operator, proves the product rule and applies Green's formula to a product of tests. The weak cutoff equation then uses the closure argument in [TraceCutoffV7](TraceCutoffV7.lean).

[TraceChartFormsV7](TraceChartFormsV7.lean) derives the single-chart identity in (2.8). Wedge a chart form on the left by $dz_i\wedge d\bar z_j$ and take its ANNS density. Multiplication by $2^n i/(2\pi)$ gives the complementary scalar coefficient. Applying the ANNS formula for $dd^c$ to simple tensors and summing gives the mixed derivatives. Only the full exterior word contributes to the top degree. Normalizing against $\omega^n/n!$ gives the real volume density $2^n\det A$ for the chart matrix $A$. Its positivity and continuity follow from positive definiteness and the smooth chart form of $\omega^n$. The proof also checks compact support before treating the coefficients as ANNS test functions.

[TracePatchV7](TracePatchV7.lean) compares the reconstructed atlas on each trivializing open with the restricted ambient atlas. The chart change is holomorphic and its real derivative is invertible. [TraceRealizeV7](TraceRealizeV7.lean) uses the complementary pairing in ANNS III.1 to recover the exterior coefficients. The resulting algebra isomorphism converts a smooth field of alternating forms into an ANNS chart form.

[TraceDifferentialV7](TraceDifferentialV7.lean) splits the real differential into its Wirtinger components. For the action of $J$ on form arguments, the $d^c$ convention gives $d(Ja)=4\pi J(d^c a)$. [TraceTransportV7](TraceTransportV7.lean) passes to a real integration chart by the chain rule. The smooth local inverse gives smoothness of all components in the complex chart. Uniqueness of the derivative of a germ and injectivity of the realization give both first derivative rules in `PL.MetricChart.forms`. This constructs the test coordinates used in (2.8).

[TraceMixedV7](TraceMixedV7.lean) starts with the coefficient of $dd^c$ on compact tests supported in one complex chart. Polarization and the directional splittings in ANNS convert the mixed derivatives to horizontal tests. The scalar multiples of the tests absorb the Haar factors. A positive chart density gives the reverse absolute continuity needed to transfer the identity. A partition of unity on the compact support then gives `PL.Display`. The direct formula needs only this decomposition and the local equation.

[TraceEnergyV7](TraceEnergyV7.lean) takes the closure of the gradients of compactly supported smooth tests in each $\Omega\cap V_j$. The spaces can differ with $j$. The gradient of the cutoff solution belongs to this closure and agrees with the original weak gradient almost everywhere on the support of the weight. [TraceErrorV7](TraceErrorV7.lean) uses the inverse frame and the ANNS exterior algebra to form the coefficient of
$dv\wedge d^cw\wedge dd^c\varphi_j\wedge\omega^{n-2}/(n-2)!$
relative to the Kähler volume. The corresponding operators are extended by zero outside $\Omega$. The proof identifies the limiting error with the integral for the original gradient and sums it to zero using $\sum_j dd^c\varphi_j=0$ on $\Omega$.

[TraceBoundsV7](TraceBoundsV7.lean) proves the bounds used at line 624 of the paper. Compactly supported smooth tests can realize a prescribed basis of gradients at a point. Their Gram matrix and their pairings with the error operator are continuous by the metric identity and the top coefficient formula. Invert the Gram matrix near the point, use the measurable frame there, and pass to a finite cover of the compact closure. This gives measurability and a uniform bound for each error operator.

[TraceCotangentV7](TraceCotangentV7.lean) computes the mixed coefficient of $dv\wedge d^c u\wedge\omega^{n-1}$ relative to the Kähler volume. Pullback by the complex structure swaps the covectors and preserves the top degree. The trace formula for the symmetrized product in a unitary basis gives the real gradient pairing with factor $4\pi/(n-1)!$.

[TraceFramesV7](TraceFramesV7.lean) constructs a fiberwise bijective real frame for the energy space. The initial axes are chosen separately at each point. Around a point, take compactly supported tests with prescribed differentials and orthogonalize their gradients. The coefficients against every test gradient are measurable because the inner products are continuous. A countable disjoint refinement gives the global choice. Thus `MetricFrame.exists_frame` supplies a frame in which all test gradients are measurable. The Poincaré bound can be stated using just the scalar energy integral.

[TraceEllipticV7](TraceEllipticV7.lean) proves interior regularity in Lemma 2.1. Green's identity passes to the closure of the Dirichlet graph. For a complex test in real coordinates, its real and imaginary parts yield the dual equation with the volume density on both sides. The lower bound on the density gives local $L^2$ for Lebesgue measure. [ANNS I.8.40](https://github.com/takayuki-koike-math/anns-lean/blob/v0.89.0/ANNS/ChapterI/EllipticForcedWindow.lean) then gives a smooth representative near the point. The hypotheses of `LocalEllipticCharts` involve only the metric and tests.

[TraceOperatorV7](TraceOperatorV7.lean) supplies `LocalEllipticCharts` from the real divergence formula. The differential expressions of ANNS Chapter I give the second-order coefficient array with principal symbol $\sum_{i,j}a^{ij}\xi_i\xi_j$. Positive definiteness at the center proves ellipticity there. Shrinking the chart gives the lower bound on the density. Real and imaginary parts of compactly supported complex tests extend by zero, so the operator identity is only needed for real ambient tests.

[TracePotentialV7](TracePotentialV7.lean) proves the implication of Demailly I (6.18) used in Lemma 2.3. [Oka's embedding theorem](https://github.com/takayuki-koike-math/anns-lean/blob/v0.89.0/Oka/SteinManifolds.lean) gives a proper holomorphic embedding. Extend the Stein coordinate functions through this map and compose with the inverse chart to get a local left inverse. Its differential proves injectivity of the embedding differential. The squared Euclidean norm pulls back to a smooth exhaustion with positive Levi form by ANNS III.2.83 and III.2.85.

[TraceVolumeV7](TraceVolumeV7.lean) proves the patch identities for (2.8). Polarization in the complex chart gives the Hermitian matrix $A$ of the metric. Evaluating the top power in an ordered real frame gives $2^n\det A$. The real volume formula and compactly supported tests identify the measure with this density in the complex chart. This constructs `PL.MetricChart` for each patch. The measurable inverses of the real charts for Lemma 2.1 give the Borel structure on the domain by `LocalOperatorCharts.borel`. This also proves measurability of the complex charts.

[TraceSteinV7](TraceSteinV7.lean) glues local smooth representatives of the weak solution on a countable subcover by a smooth partition of unity. `Trace.theorem_1_1_of_local_pseudoconvexity` uses the constructions above for the sign, the equality criterion, a Levi-flat basis in the equality case, and the assertions for every smooth flat metric.

### Tensor integrals and the limit in Lemma 2.3

[TraceTensorV7](TraceTensorV7.lean) reads a real $(1,1)$-form with matrix $A$ as $G^{-1/2} A G^{-1/2}$ in a chart with Kähler matrix $G$. It uses `ANNS.OrderedEigenvalues.relativeMatrix`, its continuity and its Hermitian symmetry. The coframe identities of (2.2) and the transformation of the volume form show that the trace and the real inner product agree in overlapping charts. The curvature of the reference metric and $dd^c f$ of a smooth function both belong to the space of continuous forms used here.

[TraceTensorSpaceV7](TraceTensorSpaceV7.lean) uses one measurable choice of charts for all the forms. It refines a countable cover by balls with null frontier so that the chart is fixed on open pieces covering almost every point. Real forms map injectively into measurable matrix fields modulo equality almost everywhere. The ambient Hilbert space is the real $L^2$ space of complex matrix entries. Compact support gives an $L^2$ representative of the curvature. The proof supplies `GeometricPairing`, the continuity of contraction and the identities for multiplication by $\sqrt{\varphi_j}$. The embedding of continuous forms requires no prior $L^2$ bound on $dd^c f$.

[TraceTensorLevelsV7](TraceTensorLevelsV7.lean) glues local smooth extensions up to the boundary to compute the Hessian on $U_k$. It then extends **the Hessian** by zero. `Trace.Tensor.Reader.realize` constructs $A_k$ in $L^2$, proves $\Lambda_\omega A_k=\mathbf 1_{U_k} F/(4\pi)$ from the interior equation, and expresses the two norm differences as the integrals of $(dd^c u_k)^2\wedge B_\omega$ with weights $1$ and $\varphi_j$.

[TraceTensorTestsV7](TraceTensorTestsV7.lean) passes from integration by parts on the finite sublevels to the test system of `SteinData`. On a fixed chart piece in $\{\varphi_j\ne 0\}\cap\Omega$, scalar smooth compactly supported tests times constant matrices detect equality almost everywhere. The exterior part of a putative limit is tested against itself. This proves the weighted identification needed in the paper. No assertion about the unweighted limit away from the support of the cutoff is required.

[`Trace.theorem_1_1_of_tensor_tests`](TraceTensorProofV7.lean) takes the local test identities as part of `Trace.Tensor.Solutions`. The following steps derive the identities needed for Lemma 2.3 directly from the finite Dirichlet problems.

[TraceTestFormsV7](TraceTestFormsV7.lean) applies compact Stokes for $d$ and $d^c$. For $g$ smooth and compactly supported, $b$ smooth, and $T$ closed under both operators, the top degree coefficients give
$$
\int_\Omega g\,dd^c b\wedge T=\int_\Omega b\,dd^c g\wedge T.
$$
The two choices $T=\omega^{n-1}$ and $T=dd^c\psi\wedge\omega^{n-2}$ give the trace and mixed tests via the ANNS coefficient identities. [TraceTestIntegralV7](TraceTestIntegralV7.lean) realizes the right hand side as one continuous functional of the Dirichlet gradient. Its density is supported in $\operatorname{supp}g$. This avoids differentiating a measurable choice of frames.

[TraceTestSublevelsV7](TraceTestSublevelsV7.lean) recovers the scalar from the gradient by the continuous inclusion into $L^2$. For each $U_k$ it proves that the recovered pair belongs to the closed Dirichlet graph on $U_k$. The same inclusion recovers $u=\chi f$ on $U$. Once $\operatorname{supp}g\subset U_k$, the functional evaluates both on $u$ and on $u_k$.

[TraceTestLimitV7](TraceTestLimitV7.lean) identifies a weak limit $Z$ with the zero extension of $dd^c u$ from $U$. The trace and mixed tests show that the difference is orthogonal almost everywhere on $U$ to the Hessian of each fixed smooth potential. Using $u$ itself gives $|Z-dd^c u|\leq |Z|$ there. Thus the difference is an $L^2$ test even before knowing that $dd^c u$ is in $L^2$. Pairing with the zero-extended $A_k$ proves that the difference vanishes. [TraceTestProofV7](TraceTestProofV7.lean) supplies the tests for `SteinData`, using $\chi=1$ near $\operatorname{supp}\varphi_j$ to pass to the weighted Hessian of $f$.

[TraceTestMetricV7](TraceTestMetricV7.lean) compares the traces in the two atlases using holomorphic pullback of $dd^c$. [TraceTestEquationV7](TraceTestEquationV7.lean) tests the weak equation on $U_k$ and applies Green's formula on its closed Dirichlet graph. Since $\Delta_\omega=4\pi\Lambda_\omega dd^c$, the interior equation $\Lambda_\omega dd^c u_k=F/(4\pi)$ follows almost everywhere. This gives the `equation` field of `FiniteProblems`.

[`Trace.theorem_1_1_of_boundary_data`](TraceBoundaryProofV7.lean) uses these results with `BoundaryProblems` as input. The following steps construct this input for Lemma 2.3.

[TraceDirichletGradientV7](TraceDirichletGradientV7.lean) localizes the closed Dirichlet graph by smooth cutoffs. On $U_k$ the weak gradient agrees almost everywhere with the gradient of the smooth representative. On the complement, orthogonality to the zero-extended test gradients gives vanishing almost everywhere, including on the frontier. [TraceSublevelErrorV7](TraceSublevelErrorV7.lean) then identifies the continuous quadratic error on this gradient with $\int_{U_k}du_k\wedge d^c u_k\wedge dd^c\varphi\wedge B_\omega$. [TraceBoundaryFormsV7](TraceBoundaryFormsV7.lean) identifies the unweighted and weighted squares using pullback of the Levi form and the top coefficient in the ambient metric.

[TraceFaceMeasureV7](TraceFaceMeasureV7.lean) pushes the chart face measures forward with the nonnegative partition weights and volume density. The sum gives a single measure for all primitives. [TraceFaceStokesV7](TraceFaceStokesV7.lean) proves measurability of the boundary coefficient from its chart values. Compactness of the closed sublevel gives one smooth cutoff equal to one on a neighborhood of that set. Multiplication by the cutoff preserves the derivative there and the oriented face coefficient on the frontier, so the proof applies `ANNS.BoundaryDomainCharts.stokes`. The interior integral is over the strict sublevel. [TraceLevelChartsV7](TraceLevelChartsV7.lean) reads both the $d$ and the $d^c$ rules on the same frontier with the factor $1/(n-2)!$ included in the measure.

[TraceBoundaryIntegralV7](TraceBoundaryIntegralV7.lean) uses $u_k=0$ on $\partial U_k$ in the two integrations by parts. With $B_\omega=\omega^{n-2}/(n-2)!$, `BoundaryIntegration.weighted` proves the signed identity before applying the boundary sign calculation of Lemma 2.2.

$$
\int_{U_k}\varphi(dd^c u_k)^2\wedge B_\omega
=\int_{\partial U_k}\varphi\,d^c u_k\wedge dd^c u_k\wedge B_\omega
-\int_{U_k}du_k\wedge d^c u_k\wedge dd^c\varphi\wedge B_\omega.
$$

[TraceSublevelProofV7](TraceSublevelProofV7.lean) glues local smooth extensions of the solution and cuts off outside a neighborhood of $\overline{U_k}$. It constructs `SublevelStokes` and `BoundaryProblems` using the integral identifications above. [`Trace.theorem_1_1_of_level_charts`](TraceStokesProofV7.lean) uses this construction with `LevelCharts` as input.

[TraceLevelFunctionV7](TraceLevelFunctionV7.lean) extends $\rho$ smoothly to $X$ for each chosen level $t$. A cutoff equal to one near the closed sublevel preserves the germ of $\rho$ there. The extension stays above $t$ on the complement of the closed sublevel. [TraceOrientedLevelV7](TraceOrientedLevelV7.lean) uses [`Boundary.refine_cover`](BoundaryAtlas.lean) and [`VolumeCharts.transport`](VolumeTransport.lean) to obtain oriented charts with transverse coordinate $t-\rho$ and the same Kähler volume measure as on $X$.

[TraceDerivativeChartsV7](TraceDerivativeChartsV7.lean) uses the ANNS smooth pullback and the exterior derivative of a pullback to transfer the derivative of an ambient form to the adapted atlas. [TraceRealFaceV7](TraceRealFaceV7.lean) shows that taking real parts commutes with the two coefficient calculations. [`OrientedLevel.reads`](TraceLevelFormsV7.lean) identifies the derivative coefficient with the normalized top coefficient times the volume density. On the boundary the outward sign cancels the minus sign in $d(t-\rho)$, so the face coefficient is read from $d\rho\wedge w$. For $d^c$ the primitive used in the ordinary Stokes formula is $(4\pi)^{-1}J^*w$. The complex structure preserves the top coefficient.

[`Tensor.level_charts`](TraceLevelFormsV7.lean) constructs both witnesses and the boundary evaluation for every ambient form, independently of the solution. [`Trace.theorem_1_1_of_ambient_volume`](TraceAmbientProofV7.lean) constructs the ambient calculus with [`Domain.model`](Realization.lean) and supplies these charts to the preceding proof.

[`Trace.theorem_1_1_of_restriction`](TraceRestrictionProofV7.lean) uses the single $\omega$ of the paper. [TraceOpenMetricV7](TraceOpenMetricV7.lean) gives the open set the ANNS atlas of the restricted centered complex charts. The inclusion is the identity in these coordinates near each center. The ambient coefficient transformation law gives the local expression of the restricted section throughout each chart. This proves smoothness and closedness and realizes the section in the ANNS form space. In particular, `Tensor.Restriction` is now a conclusion.

[TraceOpenMeasureV7](TraceOpenMeasureV7.lean) restricts the oriented real cover. Extending compactly supported continuous tests by zero gives the integral formula on the restricted targets for $\nu=\mu.\mathrm{comap}(\Omega\hookrightarrow X)$. [TraceOpenVolumeV7](TraceOpenVolumeV7.lean) compares the real-to-complex coordinate maps near each point. Equality of their derivatives and of the metric coefficients identifies the top form, so $\nu$ is the volume of $(\omega|_\Omega)^n/n!$. The construction takes place before choosing a divisor.

For Lemma 2.1, [TraceOperatorSmoothV7](TraceOperatorSmoothV7.lean) derives smooth real coordinates, their smooth inverses and a smooth positive density $\rho$ from the ambient charts and the top form. [TraceOperatorVolumeV7](TraceOperatorVolumeV7.lean) recovers the measure change of variables by uniqueness from compact tests on $\Omega$, where the volume is finite. [TraceOpenOperatorV7](TraceOpenOperatorV7.lean) constructs `LocalOperatorCharts` from the coordinate divergence formula in these charts. The inverse is set to a fixed point off the chart target for measurability. This choice has no effect on the differential expression or the integral.

[`Trace.theorem_1_1_of_kahler_form`](TraceLaplacianProofV7.lean) constructs the ambient charts and proves `Trace.OnOpen.CoordinateDivergence` for the preceding theorem. [TraceAmbientAtlasV7](TraceAmbientAtlasV7.lean) takes a bounded real chart around each point of $X$ and orients it by $\omega^n/n!$. [TraceAmbientMeasureV7](TraceAmbientMeasureV7.lean) glues the local measures on a disjoint refinement of a countable subcover. Agreement on overlaps recovers the integral formula in every original chart. The resulting Borel measure is finite on compact sets. Its total mass on $X$ may be infinite.

[TraceCometricV7](TraceCometricV7.lean) identifies the real metric $g(v,w)=\omega(v,Jw)$ in the axes of a unitary frame. [TraceCoordinateGradientV7](TraceCoordinateGradientV7.lean) uses the duals of the coordinate differentials to construct $a^{ij}=\rho\langle dx^i,dx^j\rangle_{g^{-1}}$. It proves $a g=\rho I$ and positive definiteness throughout the chart. Here $\rho$ is the density of $\omega^n/n!$.

[TraceFluxV7](TraceFluxV7.lean) reads the signed coefficients of a form of degree $2n-1$ using `ANNS.BoxFormStokes.extDeriv_coefficient`. For a smooth compactly supported ambient test $v$, [TraceDivergenceV7](TraceDivergenceV7.lean) applies this to $4\pi d^c v\wedge\omega^{n-1}/(n-1)!$. A compactly supported test agreeing locally with $x^i$ identifies the $i$th coefficient with $\sum_j a^{ij}\partial_j v$. Taking a cutoff coordinate for $v$ also proves smoothness of each $a^{ij}$ without differentiating the pointwise frames. Since $d\omega=0$, the top coefficient of the exterior derivative gives the two identities `laplacian_eq` and `laplacian_trace`.

$$
\rho^{-1}\sum_i\partial_i\Bigl(\sum_j a^{ij}\partial_j v\Bigr)=\Delta_\omega v=4\pi\Lambda_\omega dd^c v.
$$

### Lemma 2.1 on the connected ambient manifold

[`Trace.lemma_2_1_of_kahler_form`](TraceDirichletLemmaV7.lean) uses the geometric hypotheses of Lemma 2.1. It constructs the same frame for all loads in $L^2(\Omega)$. The solution is the pair of the scalar and its gradient in the closure of the zero-extended test pairs. [TraceZeroGraphV7](TraceZeroGraphV7.lean) proves that the scalar almost everywhere on $\Omega$ determines the entire pair. The load can have arbitrary values off $\Omega$. The theorem gives the integral identity against every test in the Dirichlet graph, uniqueness and smooth interior regularity for smooth loads.

[TracePoincareBall](TracePoincareBall.lean) bounds the mean square oscillation on a coordinate ball. Integrating from each endpoint of a segment to its midpoint bounds the change of variables uniformly. Averaging over one endpoint gives a constant for each test. [TracePoincareMetricV7](TracePoincareMetricV7.lean) identifies the quadratic form of $a$ with $\rho |du|_{g_\omega}^2$. Compactness on the unit sphere of covectors gives a uniform lower bound on a closed ball inside the chart. [TracePoincareMeasureV7](TracePoincareMeasureV7.lean) and [TracePoincareComparisonV7](TracePoincareComparisonV7.lean) transfer the oscillation estimate to the Kähler volume.

[TracePoincareGlobalV7](TracePoincareGlobalV7.lean) starts on the nonempty open complement of the closure of the auxiliary domain. The extended tests vanish there. An overlap of positive volume controls the local constant by the previous bound and the oscillation. The points with a neighborhood estimate form a nonempty open and closed set. Connectedness of $X$, as in Theorem 1.1, and compactness of the closure give [`Poincare.energy_poincare`](TracePoincareV7.lean). The estimate passes to the Dirichlet graph by the zero extension in the paper.

### Integration over singular components in (2.8)

[Trace.theorem_1_1_direct_v7](TraceResolutionProofV7.lean) starts with the effective Weil divisor $D$ on $X$. The support is compact and connected, hence nonempty. The ANNS local equations give the divisor line bundle and its canonical section. The proof keeps the statement `Trace.ResolvedConclusion`, including uniqueness of the ambient current.

On each trivializing open, [PL.LocalData.identify](TraceDivisorV7.lean) applies [ANNS III.2.99, `theorem_2_99_direct`](https://github.com/takayuki-koike-math/anns-lean/blob/v0.89.0/ANNS/ChapterIII/DirectLelongPoincare.lean) to the actual equation. The Cartier condition ensures the equation is nonzero somewhere on each connected component. The smooth test data contain only the horizontal decomposition. The resulting local integration current gives the logarithmic term of (2.8). The smooth weight gives the curvature term.

[TraceResolvedIntegralV7](TraceResolvedIntegralV7.lean) uses [ANNS III.2.96](https://github.com/takayuki-koike-math/anns-lean/blob/v0.89.0/ANNS/ChapterIII/AnalyticIntegral.lean) for the unique, absolutely convergent integral over the regular part of each component. For each ANNS test form $\eta$ on a patch, `PL.Frame.divisor_eq_regular_sum` uses [III.2.98](https://github.com/takayuki-koike-math/anns-lean/blob/v0.89.0/ANNS/ChapterIII/DirectDivisorIntegration.lean) to obtain

$$
T_D(\eta)=\sum_{P\,\cap\,\operatorname{supp}\eta\ne\varnothing}
m_P\int_{P_{\mathrm{reg}}}\eta .
$$

The sum runs over the finitely many components of nonzero multiplicity meeting the support. `PL.IntegrationData.action_regular` applies this formula to the horizontal tests used for the $dd^c$ coefficient in (2.8).

If smooth modifications are given, `PL.IntegrationData.action_components` also computes the action by integration upstairs. [TraceResolutionV7](TraceResolutionV7.lean) and the earlier entry points `Trace.theorem_1_1_resolved_v7` and `Trace.theorem_1_1_of_anns_resolution` remain available for this comparison. The direct theorem requires no such choice in any dimension.

The local Poincaré–Lelong formula identifies the action for each decomposition. A partition of unity then gives agreement on every compact test in $\Omega$. Restriction and a cutoff near $Y$ give agreement on **all** ambient forms in the fixed model on $X$, including the form defining $q_\omega(D)$. There is no claim of uniqueness for arbitrary extensions to noncompact tests on $\Omega$.

### The degree in the introduction

[TraceDegreeProofV7](TraceDegreeProofV7.lean) states `Trace.theorem_1_1_degree_v7` for local equations of $D$ on $X$. It constructs the current with multiplicities on $\Omega$, extends its action to forms on $X$ and proves the following equality for every smooth Hermitian metric $h$ on $[D]$.

$$
q_\omega(D;h)
=\frac{1}{(n-2)!}\,T_D^X\!\left(\frac{i}{2\pi}\Theta_h\wedge\omega^{n-2}\right)
=\frac{1}{(n-2)!}\,T_D^\Omega\!\left(\frac{i}{2\pi}\Theta_{h_0}\wedge(\omega|_\Omega)^{n-2}\right).
$$

Here $h_0$ is the metric on $\Omega$ from the proof of (2.9). Its curvature has compact support. No extension of $h_0$ to $X$ is needed.

1. [TraceDegreeClosedV7](TraceDegreeClosedV7.lean) tests (2.8) on exact forms and applies compact Stokes to prove closedness. [TraceDegreeSupportV7](TraceDegreeSupportV7.lean) uses the local Poincaré–Lelong formula to prove vanishing on compact tests that vanish near $Y$.
2. [TraceDegreeRestrictionV7](TraceDegreeRestrictionV7.lean) restricts the divisor equations and metric and identifies the curvature. [TraceDegreeFormsV7](TraceDegreeFormsV7.lean) proves that restriction commutes with the exterior derivative. The construction beginning in [TraceKahlerV7](TraceKahlerV7.lean) now retains the representatives of forms and their derivatives in the resulting model.
3. [TraceDegreePushV7](TraceDegreePushV7.lean) multiplies a restriction by a cutoff equal to one near $Y$. [TraceDegreeIdentificationV7](TraceDegreeIdentificationV7.lean) shows that every compact test with the same germ there gives the same action. This determines $T_D^X$ uniquely from $T_D^\Omega$. Localizing a primitive proves $T_D^X(dv)=0$ even for noncompactly supported $v$.
4. [TraceDegreeAmbientV7](TraceDegreeAmbientV7.lean) defines `Trace.qOmega` and proves independence of $h$ using $d\omega=0$ and the exact change of curvature. [TraceDegreeMetricV7](TraceDegreeMetricV7.lean) cuts off the log ratio of $h|_\Omega$ to $h_0$ near $Y$. Its $dd^c$ term pairs to zero, giving the equality above in `Trace.qOmega_eq`.

The identification and metric independence precede the boundary regularity argument.

### Self-intersection on a surface

[TraceSurfaceProofV7](TraceSurfaceProofV7.lean) specializes Theorem 1.1 to an effective Weil divisor $D$ with compact connected support on a complex surface. For every smooth reference metric $h$ on $[D]$, it proves

$$
q_\omega(D;h) = D\cdot D =
\sum_{P\subset\operatorname{Supp}D} m_P\deg_{\widetilde P}(\nu_P^*[D]).
$$

The sum is over the prime components, with $\nu_P$ the normalization map followed by inclusion into $X$. The degree on each normalized curve already uses the full divisor line bundle. In particular, multiplicities enter both arguments of the pairing. The integer on the right is [ANNS III.2.144](https://github.com/takayuki-koike-math/anns-lean/blob/v0.89.0/ANNS/ChapterIII/IntersectionPair.lean), with [normalization](https://github.com/takayuki-koike-math/anns-lean/blob/v0.89.0/ANNS/ChapterIII/CurveNormalizedIntersection.lean) supplying the smooth models. The surface itself need not be compact.

[TraceSurfaceCycleV7](TraceSurfaceCycleV7.lean) evaluates the ANNS global integration current on any cutoff of the Chern form equal to that form near the support. In dimension two the divided power of $\omega$ in the introduction is one. The proof uses the ANNS geometric current and the integer pairing independently defined by degrees. This comparison needs neither a pseudoconvex neighborhood nor boundary regularity.

[TraceSurfaceIdentificationV7](TraceSurfaceIdentificationV7.lean) proves the same equality for `Trace.qOmega` in the manifold proof. The steps follow the compact curvature calculation in (2.9).

1. [TraceSurfaceMetricV7](TraceSurfaceMetricV7.lean) identifies the local metric weights using the Weil equations. [TraceSurfaceAdaptedV7](TraceSurfaceAdaptedV7.lean) chooses a metric on $X$ whose curvature is supported on a compact subset of $\Omega$.
2. [TraceSurfaceSquareV7](TraceSurfaceSquareV7.lean) and [TraceSurfacePairingV7](TraceSurfacePairingV7.lean) test (2.8) on closed forms and use compact Stokes to change the first curvature factor. [TraceSurfaceTransferV7](TraceSurfaceTransferV7.lean) transfers the square integral to $X$.
3. [TraceSurfaceChernV7](TraceSurfaceChernV7.lean) uses the local weight formula for the Chern form. [TraceSurfaceTopV7](TraceSurfaceTopV7.lean) and [TraceSurfaceDensityV7](TraceSurfaceDensityV7.lean) compare the top coefficients, including the real volume factor $2^2$.
4. [TraceSurfaceChartV7](TraceSurfaceChartV7.lean), [TraceSurfaceIntegralV7](TraceSurfaceIntegralV7.lean) and [TraceSurfaceCompareV7](TraceSurfaceCompareV7.lean) identify the two integrals chart by chart. The [ANNS integral formula](https://github.com/takayuki-koike-math/anns-lean/blob/v0.89.0/ANNS/ChapterIII/SurfaceGeometricPair.lean) then yields the classical integer.

The proof for general $n$ now retains the logarithmic current in (2.8) that it already constructs. The [surface specialization](TraceGTSurfaceV7.lean) combines this identification with the proof of boundary regularity to deduce $D^2\leq 0$ and the equality criterion.

### Boundary regularity in Lemma 2.3

[`Trace.theorem_1_1_v7_complete`](TraceGTProofV7.lean) returns [`Trace.DegreeAndNeighborhoods`](TraceGTProofV7.lean). In the earlier [direct statement](TraceResolutionProofV7.lean) the sign and equality conclusions followed from an implication with a boundary regularity premise. Here [`Tensor.frontier_smoothness_v7`](TraceGTSublevelV7.lean) supplies its proof for every sublevel problem. The hypotheses of the final theorem concern the manifold, divisor and domain of the paper. See the [argument list and axiom checks](Audit.lean).

The proof of Lemma 2.3 uses the smooth Dirichlet case of Gilbarg–Trudinger, Theorem 8.13. The proof below treats the divergence operator in these coordinates with smooth coefficients. It makes no claim about the full range of coefficients or boundary data in that reference.

1. [Boundary charts](TraceGTChartV7.lean) take the regular sublevel to $z_i>0$. [The energy comparison](TraceGTEnergyV7.lean) and [approximation sequence](TraceGTSequenceV7.lean) give convergence in the Dirichlet graph on a whole ball after zero extension. [The transformed equation](TraceGTDualV7.lean) holds on the positive side. The matrix and the load both contain the density. [The sublevel construction](TraceGTSublevelV7.lean) includes the factor $4\pi$ of the normalized equation and uses the [smooth extended load](TraceFrontierSmoothV7.lean).
2. [The half-ball problem](TraceGTProblemV7.lean) permits an $L^2$ load so the argument can be iterated. Test with the [negative backward difference of a localized forward difference](TraceGTTangentialV7.lean) of a smooth Dirichlet approximant. [Pass to the limit at fixed displacement](TraceGTDiagonalV7.lean). [Ellipticity](TraceGTCoerciveV7.lean), [translation estimates](TraceGTShiftV7.lean) and [the load estimate](TraceGTLoadV7.lean) give a [bound uniform in the tangential displacement](TraceGTEstimateV7.lean). The [mixed derivatives](TraceGTMixedV7.lean) and the [equation for the pure normal derivative](TraceGTNormalV7.lean) yield [all second weak derivatives in $L^2$](TraceGTSecondV7.lean) on the smaller positive half-ball, up to its face.
3. [Tangential approximants](TraceGTApproxV7.lean) and [the midpoint identity](TraceGTConvexV7.lean) give strong convergence in the graph for the tangential derivative. The [new load](TraceGTDifferentiateV7.lean) includes derivatives of the coefficients. [The differentiated problem](TraceGTStepV7.lean) and [normal recovery](TraceGTRecoverV7.lean) give [`HalfBallProblem.boundary_regular`](TraceGTHigherV7.lean), the local gain from $H^m$ to $H^{m+2}$ for every natural $m$. The [definition](TraceGTGermV7.lean) permits the radius to depend on the point and the order.
4. [Localize](TraceGTLocalizeV7.lean) with a compact cutoff. [Interpolation](TraceGTWeightsV7.lean) gives one system of reflection weights with all normal moments equal to one. The [series](TraceGTExtensionV7.lean) converges in $L^2$. [Cancellation at the face](TraceGTReflectionPairV7.lean) shows that weak derivatives of every order extend in the same family. The [distributional identity](TraceGTDistributionV7.lean) and [Sobolev argument](TraceGTSobolevV7.lean) use ANNS I.8 to give [a smooth representative](TraceGTSmoothV7.lean). Only the restriction to the positive side agrees with the original solution. [Returning to the manifold](TraceGTReturnV7.lean) gives the local representatives required by Lemma 2.3.

[Interior regularity](TraceSublevelHarmonicV7.lean) uses ANNS I.8.40 after subtracting the cut solution. [TraceSublevelGlueV7](TraceSublevelGlueV7.lean) glues the resulting representatives up to the boundary.

The zero boundary value in Lemma 2.3 is a consequence. If a smooth extension were nonzero at a boundary point, multiplying by a local reciprocal would give a [Dirichlet pair](TraceZeroGraphV7.lean) whose scalar is locally the indicator of $U_k$ and whose gradient vanishes there. Green's formula and [ANNS interior regularity](TraceZeroTraceLocalV7.lean) give a continuous representative near the point. The [two open sides of the regular level](TraceZeroTraceWindowV7.lean) force incompatible limits. [TraceZeroTraceV7](TraceZeroTraceV7.lean) concludes that the extension vanishes on the frontier.

## Theorem 1.2

[Theorem12](Normalized/Theorem12.lean) proves `Gamma.Family.Tubes.theorem_1_2_anns`. It gives a single connected noncompact surface and a smooth elliptic curve satisfying (1), (2) and (3), with no hypotheses. The [detailed proof guide](Normalized/README.md) explains the construction and the two arguments for (3).

1. [FamilyCharts](Normalized/FamilyCharts.lean) and [FamilyFiber](Normalized/FamilyFiber.lean) construct the family for $f_\lambda(w)=\lambda w+w^2$ and identify each fiber with the ANNS IV.7 suspension. [ClosedFamily](Normalized/ClosedFamily.lean) and [DiskInteriors](Normalized/DiskInteriors.lean) construct a family of closed tubes and their common open restriction. [TubeNormal](Normalized/TubeNormal.lean) proves that the integral first Chern class of the normal line vanishes. [NormalDegree](Normalized/NormalDegree.lean) computes its degree on the induced complex curve. [GammaClass](Normalized/GammaClass.lean) identifies the condition in the paper with ANNS IV.8.5 on that curve.
2. [GammaExample](Normalized/GammaExample.lean) proves `lemma_3_1_and_density`. At a root of unity the [marked suspension](Normalized/MarkedModel.lean) gives finite type and [UedaPotential](Normalized/UedaPotential.lean) applies ANNS V.4.6. The [local expression](Normalized/Expression.lean), [tubular coordinates](Normalized/SuspensionTube.lean) and motion of the fibers give the open dense sets $G_j$. Infinite type and the absence of a flat neighborhood express class $(\gamma)$.
3. [CycleChoice](Normalized/CycleChoice.lean) selects a parameter with small periodic orbits inside $\bigcap_j G_j$. [ForumFiniteness](Normalized/ForumFiniteness.lean) gives the finiteness on the curve used in (3). Continuity and compactness give a uniform upper bound on an open neighborhood. This proves the conclusion for the selected pair. The [separate conditional proof](Normalized/KOExample.lean) follows Koike–Ogawa for these two holonomy generators under an explicit Pérez-Marco hypothesis.

[AfterTheorem12](Normalized/AfterTheorem12.lean) adds the two conclusions immediately following the theorem. The [construction of the Kähler form and application of Theorem 1.1](Normalized/README.md#the-two-consequences-following-theorem-12) give a neighborhood $W$ in which the curve has no relatively compact locally pseudoconvex neighborhood.

[NoDivergentPSH](Normalized/NoDivergentPSH.lean) proves `Gamma.Family.Tubes.theorem_1_2_with_consequences`. For the same curve, [extension by positive infinity](Normalized/README.md#nonexistence-from-theorem-12-3) rules out continuous plurisubharmonic functions on a punctured neighborhood that diverge to positive infinity along the curve.

### Intermediate steps in Lemma 3.1

The following calculations isolate the geometric and analytic steps used in the construction above. Their hypotheses are local to the intermediate statements.

[Gamma](../DivisorNeighborhoods/Gamma.lean) proves `Gamma.lemma_3_1`. The normal expression for $\Phi$ identifies the full high level in the specified tubular neighborhood with the image of the unit circle bundle at one radius. The disk image and its closure give the required domains and compactness. In the moving fibers, local homeomorphisms transfer the topological conditions, and compactness controls the tube size.

[GammaV7](GammaV7.lean) proves that $c-\Phi$ is a regular defining function and has negative Levi form on nonzero complex tangent vectors. `Gamma.theorem_1_2_v7` uses this calculation at finite type, then the open dense sets and the Baire argument.

[GammaStabilityV7](GammaStabilityV7.lean) proves `Gamma.strongBoundary_persists` for the pulled-back defining functions. Continuity of the first derivatives and Levi evaluations in moving frames controls each direction. Compactness of the unit sphere and then of the frontier gives a uniform neighborhood of the parameter. `Gamma.theorem_1_2_of_smooth_motion` uses this result in Lemma 3.1.

[GammaNormalV7](GammaNormalV7.lean) starts with ordinary tubular coordinates and Ueda's local expression for the potential in Lemma 3.1. The inverse power $\Phi^{-1/\ell}$ extends smoothly and has positive second derivative in the normal direction. Compactness gives a common interval of increase. Inverting on the rays gives the normalized radius and its differentiability off the curve in a smaller tube. `Gamma.theorem_1_2_of_tubular_potential` uses exactly the properties needed for connectedness and boundary regularity.

[GammaMotionV7](GammaMotionV7.lean) derives continuity of the radial second derivatives from jointly smooth coordinates. It uses the compact family of closed tubes to rescale the squared norm by one constant, preserve the zero sets and obtain compact unit sublevels. Joint smoothness in charts for both directions of the local identifications gives the required continuity of differentials and Levi evaluations. The resulting statement is `Gamma.theorem_1_2_of_joint_transport`.

[GammaFamilyV7](GammaFamilyV7.lean) proves `Gamma.theorem_1_2_of_suspension_data`. The square lattice quotient gives compactness and connectedness of the curve. Unitary bundle charts identify the unit normal fibers with circles and give an open projection and a compact circle bundle. Restriction to an open disk bundle gives a connected noncompact surface. Uniform shrinking and transversality put the local formulas on Ueda's finite cover into the form used in Lemma 3.1.

For multipliers $1,\lambda$, `Gamma.torsionNormal_iff` tests a nowhere vanishing holomorphic section of a tensor power on the universal cover. Its norm is periodic, so Liouville's theorem gives the root-of-unity criterion.

[GammaSuspensionV7](GammaSuspensionV7.lean) gives `Gamma.theorem_1_2_of_family_tube`. Local closed disks over the square elliptic curve times the parameter circle give compactness of the family, the outer boundary and the fibers of the closed tube. The interior fibers are connected and noncompact. The divisor on the threefold supplies a smooth metric and its squared section norm. Compactness gives one rescaling for the family. Submersion charts and smooth local identifications in both directions give moving coordinates. Local preservation of the divisor gives equality of the corresponding curves. At finite type, the local expressions for Ueda's potential give a finite cover after shrinking.

[GammaHolonomyV7](GammaHolonomyV7.lean) implements the flow argument of Lemma 3.1. Differentiating the inverse submersion charts lifts each real parameter direction. The same partition of unity on the threefold and its restriction to the divisor preserve tangency. ANNS I.8 supplies the local flows. Their parameter translations, the inverse maps in reverse order and preservation of the curve give the local fiber identifications near compact sets.

[GammaSubmersionV7](GammaSubmersionV7.lean) supplies both sets of charts to that argument. Local parameter sections on the divisor make the restricted projection submersive. ANNS III.2.7 completes the parameter and a normal equation to simultaneous coordinates. Away from the divisor only the parameter is prescribed. The holomorphic inverse function theorem in the two remaining coordinates supplies the open fiber charts. `Gamma.theorem_1_2_of_submersions` obtains local equations from the effective Weil divisor via `WeilFrames.choose`.

[GammaProductV7](GammaProductV7.lean) constructs the complex atlas of the square torus by descent along lattice translations. The product description $\mathcal C\simeq E\times S$ gives the dimension and the local sections of the parameter projection. Slice coordinates on its levels and the embedding of the open tubes give the fiber atlases and holomorphic immersions. ANNS III.2.8(i) supplies the local quotients of defining equations of the smooth divisor. Cancellation on its dense complement gives the transition functions. `Gamma.theorem_1_2_of_product` uses this construction directly.

[GammaGluingV7](GammaGluingV7.lean) starts with the topological suspension charts of §3. The base coordinates agree and the normal changes are locally the identity, $w\mapsto\lambda w+w^2$ or a branch of its inverse specified by the polynomial equation. Local injectivity rules out a critical point on these branches. ANNS atlas descent supplies a complex structure of dimension three. The parameter projection is a holomorphic submersion. The zero section and the base projection give a proper embedding by ANNS III.2.44, identifying its smooth image with $E\times S$ over $S$. `Gamma.theorem_1_2_of_gluing` passes these conclusions to the product argument.

[GammaFlatV7](GammaFlatV7.lean) proves `Gamma.theorem_1_2_of_suspension`. The projection and zero section give each fiber a holomorphic retraction and a proper holomorphic embedding of the elliptic curve. In a flat neighborhood, the unitary transitions of `Ueda.Flat.Cocycle` make the modulus of the defining coordinate single valued. At its maximum on the closure of a sufficiently small domain, restriction to the leaf through the maximum gives a nonnegative Levi direction. This excludes class $(\beta)$ for the basis of strongly pseudoconcave domains. The proof uses the same `intrinsicType` as in Theorem 1.3(2). For a continuous function with values in $\mathbb R\cup\{+\infty\}$ and plurisubharmonic off the curve, finiteness on the curve gives the required bound by compactness.

[GammaOrdersV7](GammaOrdersV7.lean) proves `Gamma.theorem_1_2_of_orders`. For the nontorsion case in §3, restrict the suspension coordinates to the fiber using the ANNS embedding criterion. For each order, correct the transverse equations for the three changes of chart in §3. At degree $m\ge 2$ the coefficient is determined by $\lambda^m-\lambda\ne 0$. The holomorphic remainder is divisible by the required power for the forward and inverse changes. A finite subcover gives defining systems of every order, hence infinite type. No convergence of the corrections is used.

## Theorem 1.3(1)

For any fixed unitary flat extension and initial generator as in the paper, see [ProofV7Statement](ProofV7Statement.lean) and [OpenCriterion](OpenCriterion.lean). The support may be singular or reducible and $D$ may have multiplicities.

### Starting from the flat structure on the compact support

[FlatCompact](Compact/FlatCompact.lean) proves `VersionSeven.flat_extension_of_compact`. Start with the given unitary flat structure on $[D]|_Y$ in ANNS III.2.123. The construction needs no neighborhood retraction as an input.

1. For the reduced ideal of $Y$, [ANNS IV.6.4–5, `ComparisonLine.closed_extension`](https://github.com/takayuki-koike-math/anns-lean/blob/v0.89.0/ANNSUedaBridge/UedaComparisonGlobal.lean#L62-L67) supplies a unitary flat line on an open neighborhood and equality of the restricted Picard class with that of $[D]|_Y$.
2. [CompactPatches](Compact/CompactPatches.lean) takes the local frames of that line and writes their circle transitions on open subsets of $X$. [CompactPull](Compact/CompactPull.lean) computes the coefficients of the pulled-back frames. [CompactTrace](Compact/CompactTrace.lean) compares the two sets of transitions as sections on reduced $Y$. The resulting identification takes the local frame vector $1$ to $1$. Compose it with a holomorphic isomorphism obtained from the equality of Picard classes.
3. [CompactPhase](Compact/CompactPhase.lean) uses ANNS III.2.130 on the compact support to check that the restricted flat class agrees with the prescribed one. The calculation uses the frames chosen in step 2.
4. The restriction isomorphism gives the generating section $\tau_0$ of the comparison line on $Y$. The results `VersionSeven.theorem_1_3_1_of_compact` and `VersionSeven.corollary_4_3_of_compact` use this same choice. The latter assumes infinite type for this comparison and generator. See the [audit](Compact/Audit.lean) for the exact statements.

### Construction with a specified retraction

[FlatExtensionV7](FlatExtensionV7.lean) also gives the construction when a continuous neighborhood retraction $r:N\to Y$ is supplied, using the endpoint of the deformation retraction cited in the paper.

1. [FlatScalarsV7](FlatScalarsV7.lean) takes the single entry of each unitary transition matrix in the given frames. [FlatRetractionV7](FlatRetractionV7.lean) pulls back the locally constant circle-valued transitions by $r$. The inverse images cover all of $N$ and cut out the original opens on $Y$. This step only uses continuity and $r|_Y=\mathrm{id}$.
2. [FlatAmbientV7](FlatAmbientV7.lean) descends the holomorphic transitions using ANNS II.3.103–104. [FlatRankV7](FlatRankV7.lean) writes the descended frames in rank one. [FlatOverlapV7](FlatOverlapV7.lean) and [FlatBundleV7](FlatBundleV7.lean) verify ANNS III.2.123 on $N$ for this same cocycle.
3. [FlatReducedV7](FlatReducedV7.lean) identifies the ideal at order zero with $\mathcal I_Y$. Reducedness turns equality of values into equality of sections even at singular points. [FlatCenterV7](FlatCenterV7.lean) and [FlatFrameIsoV7](FlatFrameIsoV7.lean) glue the identity in the prescribed frames to obtain $\widetilde N_D|_Y\simeq[D]|_Y$. The argument by values is used only on reduced spaces.
4. [FlatRatioGeneratorV7](FlatRatioGeneratorV7.lean) and [FlatDivisorV7](FlatDivisorV7.lean) use this identification to produce the generator $\tau_0$ of $[D]\otimes\widetilde N_D^{-1}$ on $Y$. Higher orders still use the quotient by $\mathcal I_Y^{m+1}$.

`VersionSeven.flat_extension_v7` gives the existence statement under the retraction hypothesis. `VersionSeven.theorem_1_3_1_of_retraction_v7` and `VersionSeven.corollary_4_3_of_retraction_v7` apply the fixed versions to this extension and generator. Infinite type remains a hypothesis of the corollary.

### Growth hypotheses and conclusion

The function $\Phi$ is smooth and plurisubharmonic on $U\setminus Y$, tends to infinity at $Y$, has complex Hessian of rank at least two and satisfies the upper growth estimate for the norm of the canonical section of $[D]$. The smooth reference metric enters through that norm. The positive exponent $b$ of the paper is called `β` in Lean.

The conclusion is that for some $m\ge 1$ no generating section on $Y_m$ restricts to $\tau_0$. The comparison line and restriction map occur explicitly in [OpenCriterion.lean](OpenCriterion.lean). In the contradiction argument, infinite type supplies a lift at each order. Lifts at different orders need only restrict to the prescribed section on $Y$.

### Proof in manuscript order

- **Equation (4.6) and Lemma 4.1.** [WeilCofinal](WeilCofinal.lean) gives the inclusions of powers of ideals. In [OpenCriterion](OpenCriterion.lean), `VersionSeven.lemma_4_1_v7` takes $q=2\mu+1$ and restricts the chosen section to $qD$ via [LineDivisor](LineDivisor.lean). [ThickAdapted](ThickAdapted.lean) and [ThickMetric](ThickMetric.lean) pass to adapted frames and construct the corrected metric. The primitive identity holds near $Y$. The two bounds of (4.5) concern the same metric.
- **Lemma 4.2.** [OpenVanishing](OpenVanishing.lean) applies [`VersionSeven.lemma_4_2`](Lemma42.lean) with $\mu>b+1$. The two truncations have distinct roles. The lower truncation makes the function zero near the outer boundary. The cutoff involving the logarithmic weight controls the integral near the divisor.
- **Equations (4.3) and (4.17).** [Equation43](Equation43.lean) gives the boundary formula. [Equation417](Equation417.lean) uses the mass estimate to get zero. [LectureLimit](LectureLimit.lean) records the two limits in the ANNS formulation. Equality of the limits alone allows infinite mass.
- **Rank and regular levels.** [OpenLevels](OpenLevels.lean) passes from the estimates to the rank bound and to the tangential Levi form on high regular levels. In [OpenCriterion](OpenCriterion.lean), `VersionSeven.rank_and_levels` chooses an integer $\mu>b+1$. [ProofV7Puncture](ProofV7Puncture.lean) transports the hypotheses from the punctured open submanifold. The rank bound contradicts the hypothesis of Theorem 1.3(1). The regular level conclusion is recorded as `VersionSeven.corollary_4_3_v7`.

## Theorem 1.3(2)

Start with [FiniteGrowth](FiniteGrowth.lean). The declaration `VersionSeven.theorem_1_3_2` uses the unitary flat structure on the restricted divisor line. The variants `theorem_1_3_2_fixed` and `theorem_1_3_2_normal` start with a fixed comparison and generator or with the normal line. All three use the same proof of `UedaGrowthAtType`.

1. [FiniteCurve](FiniteCurve.lean) uses the adapted coordinates for the distance comparison to identify the smooth support with an ANNS smooth curve. A finite subcover restricts an ANNS system to transverse equations of the same order.
2. [FiniteOrder](FiniteOrder.lean) recovers the locally constant multipliers on the curve by uniqueness of the normal derivative ratio. The [neighborhood retraction](CurveTypeV7.lean) for a smooth compact submanifold extends them to smaller ambient overlaps. Thus for every positive integer $m$, the ANNS finite type is $m$ precisely when the supremum of the intrinsic orders is $m$.
3. [FiniteUpper](FiniteUpper.lean) applies `ANNS.ChapterV.theorem_4_6_factor` to produce a single strict potential on a punctured neighborhood of the entire curve, with local two-sided estimates in transverse coordinates. [FiniteLower](FiniteLower.lean) supplies the local little-o tests to `ANNS.ChapterV.theorem_4_6_local`. This yields the constant germ that contradicts blow-up.
4. The earlier lemmas below expose the intermediate arguments. The final proof supplies both finite-type results and retains the infinite-type argument from part (1). The [audit](Audit.lean) checks all three final types and their axiom dependencies.

### Intermediate statements

[GrowthV7](GrowthV7.lean) defines `comparisonType` by the first failed lift of the prescribed generator, using the restriction maps from part (1). Each potential in `curveExponents` lives on its own punctured open neighborhood. In the infinite case `curveExponents_empty` applies part (1) directly. It needs neither distance comparison nor Ueda's finite type estimates.

[DistanceV7](DistanceV7.lean) compares $r_Y$ with the actual distance to $Y$ by coordinate projection, nearest points and compactness. It assumes adapted charts with the local equation as the second coordinate and local bi-Lipschitz bounds for the ambient distance. `VersionSeven.theorem_1_3_2_v7` combines this comparison with the intermediate exponent argument of [Order](../DivisorNeighborhoods/Order.lean). Its conclusion is the infimum formula for `comparisonType`. It retains the Kähler neighborhood, flat extension and generator from part (1), along with Ueda's existence and constancy results in the finite case. The comparison in the paper, lines 319–324, is treated below using defining equations.

[CurveChartsV7](CurveChartsV7.lean) supplies the chart hypotheses of the preceding step. `Equations.SmoothReduced` asks for a local equation with nonzero differential at each point of the curve. Completing this differential to an isomorphism and applying the inverse function theorem gives coordinates with that equation as the second coordinate. `Equations.chartDistance_of_riemannian` derives local distance estimates from the Riemannian length metric. The combined statement `VersionSeven.theorem_1_3_2_smooth_v7` requires the smooth reduced equation and the Riemannian structure in place of the adapted charts and Lipschitz estimates. The two finite type growth results and the comparison with classical Ueda type have the same status as above.

[CurveInputV7](CurveInputV7.lean) proves that the exponent set is independent of the reference metric. A generating section lifts at order zero, and failure persists at larger orders. This locates the first failed lift in the finite case. `VersionSeven.theorem_1_3_2_from_flat_v7` obtains a generator from the isomorphism on the reduced curve, constructs a reference metric and uses the distance of the given Riemannian metric. The two cited Ueda results are used only at that first failure and only on punctured neighborhoods.

[CurveGeometryV7](CurveGeometryV7.lean) starts from the ANNS complex submanifold condition and multiplicity one. A transverse coordinate vanishes on the curve. By (4.6) it is locally divisible by the chosen equation of the reduced divisor, so that equation has nonzero differential. A partition of unity supplies a smooth Riemannian metric on the ambient surface. `VersionSeven.theorem_1_3_2_submanifold_v7` works with the fixed flat extension of the paper. `VersionSeven.theorem_1_3_2_of_retraction_v7` constructs the extension from the given unitary transitions on the curve using the retraction in lines 288–296. Its continuity is only needed on a neighborhood. This step uses the cocycle pullback operations from the Ueda project.

[CurveTypeV7](CurveTypeV7.lean) proves `VersionSeven.theorem_1_3_2_curve_v7`. In the ANNS III.2.7 charts, local cutoffs shrink transverse coordinates to zero near each chosen point while fixing the curve. A finite composition gives the continuous retraction needed for pullback. The proof does not require a deformation homotopy. The given locally constant unitary transitions on the curve extend to a neighborhood with the same indices. ANNS III.2.8(ii) extends the local frame coefficients and gives the restriction isomorphism on $Y_0$. This supplies a comparison generator.

`VersionSeven.curveType_iff_lifts` expresses the comparison type by the orders admitting lifts of that generator. The comparison with defining systems follows below. The two growth results of Ueda are needed only at positive finite type. A flat structure on the restricted divisor bundle and a Kähler neighborhood remain inputs.

[CurveFlatV7](CurveFlatV7.lean) compares lifting orders with Ueda type with the fixed unitary transitions and generator of the paper. Write $u_i=w_i/a_i$ for the defining functions with holomorphic units normalized by that generator. The order condition $t_{ij}u_j-u_i\in\mathcal I_Y^{m+2}$ is equivalent to lifting the generator to $Y_m$. Both directions use the reduced ideal equality in (4.6). Representatives may be chosen separately at each order. The supremum of the attainable positive orders equals the first failed lift, including the infinite case.

`VersionSeven.theorem_1_3_2_system_v7` uses this comparison directly. It takes the flat structure on the curve and a Kähler neighborhood as in the paper. The two cited Ueda results are inputs at positive finite type, stated for the normalized defining systems above. The proof makes no comparison with other definitions via obstruction classes.

[CurveUedaV7](CurveUedaV7.lean) removes the normalization from the input defining systems. For the fixed flat structure, `CurveEquations.PointOrder` uses a single local equation divided by a holomorphic unit near each point of the curve. The overlap error is divisible by the required power with holomorphic quotient. Locally constant transitions transport the choices to the other frames. On the compact connected curve the ratio to a prescribed generator is holomorphic and nowhere zero. ANNS III.2.8(ii), the analytic pullback in Oka and the maximum principle give a single nonzero rescaling, preserving the order.

`VersionSeven.uedaOrder_iff_lift` identifies order $m+1$ with lifting to $Y_m$. In `VersionSeven.theorem_1_3_2_ueda_v7`, the same type computes the first failure for every generator. For finite type $k+1$ the two cited results of Ueda are still needed, now only under existence at order $k+1$ and failure at $k+2$. The growth formula uses these inputs for the given flat transitions.

[CurveLocalDataV7](CurveLocalDataV7.lean) starts with holomorphic frames whose changes have modulus one on the curve. ANNS III.2.8(ii) and the maximum modulus principle give the locally constant transitions of the fixed flat structure. `VersionSeven.theorem_1_3_2_local_data_v7` uses the same order comparison. For Ueda's existence result, compactness gives uniform bounds from local comparison constants. For the constancy result, the curve has empty interior, so the constants agree on overlapping neighborhoods meeting the curve. Connectedness then gives one constant near the curve. Both cited results still concern functions defined on a punctured neighborhood of the entire curve. Only the bounds and the constancy conclusion are taken locally along it.

[CurveComparisonV7](CurveComparisonV7.lean) uses the fixed transitions on the curve and transverse holomorphic defining equations on a finite cover. Equation (4.6) and the nonvanishing differential show that the local factors are units. Compactness gives a finite cover. `VersionSeven.uedaOrder_iff_transverseOrder` identifies this description with the order in the preceding comparison. `VersionSeven.theorem_1_3_2_fixed_v7` keeps the given flat extension and generator and relates order $m+1$ to the lift to $Y_m$. `VersionSeven.theorem_1_3_2_transverse_v7` also covers the construction from the curve data. The two finite-type growth results of Ueda are still cited in their local form.

[CurveGrowthV7](CurveGrowthV7.lean) compares each transverse equation with the norm of the canonical section and with the Riemannian distance to the curve. `VersionSeven.theorem_1_3_2_growth_v7` uses the two finite-type inputs for the same order. For existence the local growth bounds are expressed in the absolute value of a transverse equation. The potential is still defined on a punctured neighborhood of the whole curve. For the lower bound, take $b<c<\ell$ as in the paper. The ANNS smooth plurisubharmonicity criterion and the local comparisons yield the hypotheses of the cited constancy result in transverse coordinates. One constant germ contradicts blow-up. The proof also checks that the preceding distance-based inputs imply the two inputs used here.

[CurveIntrinsicV7](CurveIntrinsicV7.lean) allows a finite system of transverse equations with its own unitary multipliers, locally constant on overlaps. Along the curve the ratios of normal derivatives to those of a fixed first-order system are holomorphic. Their absolute values agree by unitarity. Compactness and the maximum principle give constant rescalings on a refinement. Thus `VersionSeven.intrinsicOrder_iff_lift` identifies order $m+1$ with lifting the chosen generator to $Y_m$ without specifying the multipliers in advance. This comparison itself requires no Kähler hypothesis.

`VersionSeven.theorem_1_3_2_intrinsic_v7` uses the extension and generator fixed in the paper. `VersionSeven.theorem_1_3_2_on_curve_v7` constructs both from the unitary data on the curve. Both use a Kähler neighborhood and `UedaGrowthAtType`, the existence and constancy statements for positive finite type. The linearization theorem for infinite type in the Ueda project does not supply these two analytic statements.

[CurveNormalV7](CurveNormalV7.lean) relates the normal bundle in the introduction to the restricted divisor line in Theorem 1.3(2). Start with unitary frames of the dual of the conormal sheaf $I/I^2$. Lift a conormal generator locally using the Ueda project and compare it with a local defining equation by (4.6) and Nakayama's lemma. The holomorphic unit relating them restricts to the curve and transforms by the required unitary rule. `VersionSeven.theorem_1_3_2_normal_v7` thus supplies `UnitaryOnCurve` from `UnitaryNormal`. Unitary flatness itself remains a hypothesis of the paper.

## Coefficients and integrals

[LectureMatrix](LectureMatrix.lean) derives the mixed coefficient from the determinant in the ANNS algebra. Relative to $\omega^n/n!$, for relative matrices $P,Q$ the coefficient of the mixed product with $\omega^{n-2}/(n-2)!$ is

$$
\operatorname{tr}(P)\operatorname{tr}(Q)-\operatorname{tr}(PQ).
$$

[LectureIdentity](LectureIdentity.lean) specializes the calculation to (2.2). [LectureTraceIntegral](LectureTraceIntegral.lean) identifies the chart density with the intrinsic integrand, keeping the real volume normalization separate from the divided powers. [LectureFirstTransfer](LectureFirstTransfer.lean) treats the first transfer before the total mass is known to be finite. [Geometric](Geometric.lean) constructs the local form data of [Reduction](Reduction.lean). The statement of Theorem 1.3(1) requires no `LocalForms` argument.

## Reproduce the optional build

Use Lean `v4.37.0-rc1`, Git, Python 3.10 or newer and Linux or WSL. A single checkout of [ANNS v0.89.0](https://github.com/takayuki-koike-math/anns-lean/tree/v0.89.0) ([commit 113fc6c](https://github.com/takayuki-koike-math/anns-lean/commit/113fc6c5c06e11cce6272a2432dfe3c3284423e9)) supplies all 7,928 imported modules in the table. ANNS [bundles the linearization library](https://github.com/takayuki-koike-math/anns-lean/blob/v0.89.0/docs/UEDA_SOURCES.md), along with Oka, the flat extension in IV.6, the suspensions in IV.7 and the finite-type results of V.4.6. No separate paper checkout is required.

| Source group | Imported modules |
| --- | ---: |
| ANNS outside Chapter III | 1,767 |
| ANNS Chapter III | 3,374 |
| Oka | 2,024 |
| UedaTypeLinearization | 554 |
| ANNSUeda | 127 |
| ANNSUedaBridge | 82 |

Run the following in a fresh shell from the repository root. To reuse a checkout of the same revision, replace the clone step with a path to that checkout in the next two commands.

```sh
set -eu
work=$(mktemp -d "$HOME/divisor-build.XXXXXXXX")
git clone --depth 1 --branch v0.89.0 https://github.com/takayuki-koike-math/anns-lean.git "$work/anns"
test "$(git -C "$work/anns" rev-parse HEAD)" = 113fc6c5c06e11cce6272a2432dfe3c3284423e9
python3 Bridges/prepare.py --anns "$work/anns" --dest "$work/build"
cd "$work/build"
lake exe cache get
lake build DivisorNeighborhoods Bridges.Audit Bridges.Normalized.Audit \
  Bridges.Normalized.MarkedAudit Bridges.Normalized.FamilyAudit \
  Bridges.Normalized.TubeAudit Bridges.Normalized.KOAudit \
  Bridges.Normalized.CycleAudit Bridges.Normalized.Theorem12Audit \
  Bridges.Normalized.AfterTheorem12Audit Bridges.Compact.Audit Bridges.Dirichlet.Audit
lake env lean Audit.lean
lake env lean Bridges/Audit.lean
lake env lean Bridges/Compact/Audit.lean
lake env lean Bridges/Dirichlet/Audit.lean
for name in Audit MarkedAudit FamilyAudit TubeAudit KOAudit CycleAudit Theorem12Audit AfterTheorem12Audit
do
  lake env lean "Bridges/Normalized/$name.lean" || exit 1
done
```

[prepare.py](prepare.py) follows imports from the Lean files under `Bridges/`, checks the six source groups against [sources.json](sources.json), then stages copies in the new workspace. It never runs Lake in an input tree. Each group hash covers sorted module names and UTF-8 source, with NUL separators, universal newlines, any initial BOM removed and trailing whitespace stripped. A mismatched snapshot stops preparation before the destination is created.

The script also checks the explicit module imports in these sources and the paper. It stops if it finds a cycle or if any selected ANNS module imports a module from this paper. The only other import roots allowed are `Mathlib` and `Init`. For example, [FiniteUpper](FiniteUpper.lean) and [FiniteLower](FiniteLower.lean) use V.4.6 to prove [the growth formula](FiniteGrowth.lean#L91-L155). The [example in the ANNS documentation](https://github.com/takayuki-koike-math/anns-lean/blob/v0.89.0/docs/papers/divisor/FiniteGrowthExample.lean) uses the resulting formula and lies outside both builds.

Inspect the types as well as the axiom dependencies in the [core audit](../Audit.lean), [manifold audit](Audit.lean), [audit of Lemmas 2.3 and 2.2](Dirichlet/Audit.lean), [flat extension audit](Compact/Audit.lean) and [audits for Lemma 3.1 and Theorem 1.2](Normalized/README.md#verification). The expected axiom sets are subsets of `propext`, `Classical.choice` and `Quot.sound`. Lake may replay linter warnings from upstream dependencies.
