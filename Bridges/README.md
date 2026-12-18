# Theorem 1.3(1) on a Kähler neighborhood

This optional build extends the [mathlib core](../README.md) using ANNS, Oka and the Ueda linearization library. The default `lake build` in the repository root only requires mathlib.

## Where to start

The declarations live in `DivisorNeighborhoods`. After the [verification build](#reproduce-the-optional-build), start with [VersionSeven.theorem_1_3_1_on_complement](ProofV7Statement.lean). Its hypotheses use the canonical section of the Cartier bundle, a smooth Hermitian metric near the support and plurisubharmonicity on holomorphic discs. Its conclusion addresses both Picard classes and the prescribed generator at order zero.

| Question | Lean entry point |
| --- | --- |
| What is the analytic input? | [Lecture.Plurisubharmonic](LectureDisc.lean) tests the original function on holomorphic discs by ANNS I.9. [Lecture.lines_in_charts](LectureLines.lean) and `disc_iff` give the line and Levi criteria. |
| Which lift is obstructed? | [VersionSeven.finite_type_near](OpenTheorem.lean) states failure of prolongation on an infinitesimal neighborhood. [VersionSeven.theorem_1_3_1_over](EdgeOverPicard.lean) gives the unique first failed order for each prescribed generator. [Lecture.Line.extensionEquiv](LineLift.lean) compares this to jets. |
| Does the bound depend on the flat structure? | [VersionSeven.theorem_1_3_1_endpoint](EdgeTheorem.lean) excludes every unitary flat class from the specified order onwards. [VersionSeven.first_nonflat_cartier](TwistTheorem.lean) handles the first failure when the flat structure may vary. |
| Can the rank hypothesis be weakened? | [VersionSeven.obstruction_above](EdgePicard.lean) only tests arbitrarily high points in each punctured neighborhood. [VersionSeven.obstruction_radial](EdgeRadialPicard.lean) also accepts a nonzero radial wedge at those points. |
| Which integral vanishes? | [VersionSeven.lemma_4_2_over](EdgeOverMass.lean) proves integrability and vanishing for the unique Kähler measure, using local metrics. [VersionSeven.lemma_4_2_charts](LectureVanishing.lean) gives coordinate integrals. |
| What identifies the boundary integral? | [VersionSeven.equation_4_3_ANNS](LectureBoundary.lean) treats each positive regular level. [VersionSeven.common_limit_ANNS and equation_4_17_ANNS](LectureLimit.lean) give the limit and its vanishing. |
| What happens without the rank hypothesis? | [VersionSeven.corollary_4_3_local](OpenCriterion.lean) proves the rank bound, high regular level assertion and a neighborhood basis. [VersionSeven.corollary_4_3_sheaf](LectureSheaf.lean) uses infinite type as in the paper. |

[ProofV7Independent](ProofV7Independent.lean) takes the function on $U\setminus Y$ itself, a Kähler neighborhood and an arbitrary open neighborhood carrying the reference metric. These three neighborhoods are chosen independently. The limit and growth use the neighborhood filter of $Y$ pulled back to the punctured domain. [ProofV7Puncture](ProofV7Puncture.lean) transports the disc condition and the Hessian rank. [ProofV7Final](ProofV7Final.lean) also allows rank at least two just at points arbitrarily close to $Y$ when the function diverges.

### Geometric hypotheses

Let $X$ be Hausdorff and second countable with a pure-dimensional ANNS complex atlas. A nonzero effective Weil divisor $D$ has compact support $Y$, possibly singular or disconnected. [HasKahlerNeighborhood](OpenKahler.lean) asks for an ANNS Kähler form on **some** open neighborhood of $Y$. In the theorem the rank condition implies dimension at least two. The flat extension and the initial identification are parameters of the comparison problem. Neither uniqueness of this extension nor a compatible system of lifts is assumed.

In the theorem as stated in v7 the potential is smooth on $U\setminus Y$, plurisubharmonic there and tends to $+\infty$ along $Y$. Only the upper estimate $\Phi\le C r_D^{-b}$ is used. [WeilPower](LectureGrowth.lean) expresses it locally with a choice of local equation and constant at each point. `WeilFrames.power_iff` proves equivalence to the uniform bound for every smooth reference metric. [LocalPower](LocalPower.lean) and [SmoothReference](SmoothReference.lean) prove invariance and construct such a metric. [WeilFrames.power_over](EdgeOverBound.lean) permits a metric defined just near $Y$, on a different open set from the Kähler form. The chosen values of $\Phi$ off its domain are immaterial.

### From the divisor to the comparison module

1. [LectureDivisor](LectureDivisor.lean) and [LectureSections](LectureSections.lean) take local defining equations of the Weil divisor and their unit ratios. [LectureStalk](LectureStalk.lean) compares ANNS local rings, Oka germs and Ueda germs.
2. [WeilIdeal](WeilIdeal.lean) constructs the coherent powers, including the nonreduced spaces. [WeilCofinal](WeilCofinal.lean) proves $\mathcal I_Y^\ell\subseteq\mathcal I_D^q$ **if and only if** $m_{\max}q\le\ell$. The branch calculation works even when an irreducible component has several local branches. [WeilThickening](WeilThickening.lean) constructs the inclusion maps of the spaces and proves the formula on stalks.
3. [LineDescent](LineDescent.lean), [LineGenerator](LineGenerator.lean) and [LineCoordinates](LineCoordinates.lean) give the invertible module and the criterion for generating it. [LineRestriction](LineRestriction.lean) and [LinePull](LinePull.lean) work over the quotient rings themselves. [LineDivisor](LineDivisor.lean) transports lifts through $(j+1)D$ and proves the equivalence of the two infinite-type tests.
4. [LectureJetSections](LectureJetSections.lean) and [LectureTruncation](LectureTruncation.lean) identify sections on ambient open sets with sections of the Ueda jet sheaf, compatibly with truncation. [JetUnit](JetUnit.lean) and [LineLift](LineLift.lean) show that any lift of the given generator automatically generates. [LineObstruction](LineObstruction.lean) tracks the first failed order with no compatibility imposed on the choices at positive orders.
5. [LinePicard](LinePicard.lean), [LineRatio](LineRatio.lean) and [LineComparison](LineComparison.lean) compute the difference of the two Picard classes by Čech descent on a common refinement. [LineClass](LineClass.lean) obtains $\mathcal P_D|_{Y_k}\simeq [D]|_{Y_k}\otimes\widetilde N_D^{-1}|_{Y_k}$ and proves that the order-zero condition agrees with the unitary flat structure on the support. `FlatNear` at order $k$ means that the module is isomorphic to the restriction of a unitary flat line defined near the support.
6. [TwistEquations](TwistEquations.lean) identifies the canonical meromorphic frame and the canonical section for the ANNS Cartier twist. [TwistPullback](TwistPullback.lean) treats closed subspaces, including nilpotents. [TwistRestriction](TwistRestriction.lean) computes the pullback class, its quotient by a flat class and the equivalence `classOn_mem_iff`. The set of admissible classes uses unitary flat bundles **defined near** the support.

One order suffices. Put

$$
\mu_*=\lceil b+1\rceil,\qquad K_*=m_{\max}(2\mu_*+1)-1.
$$

For $k\ge K_*$ the divisor class on $Y_k$ does not lie in this set, so no generator exists even if the flat structure and the reduced generator can vary. For a fixed flat structure and generator $\tau_0$ there is a unique $\ell$ between $1$ and $K_*$ such that a lift exists exactly for $k<\ell$. [OpenTheorem](OpenTheorem.lean) also gives the version using the strict gap of v7. [EdgeOrder](EdgeOrder.lean) compares these bounds. The saving is $2m_{\max}$ for positive integral $b$, and zero otherwise. The ideal exponent in (4.6) is sharp. These bounds on the first failed order need not be sharp.

### Two indices for the first obstruction

[ThickClass](ThickClass.lean) identifies the ANNS Picard class of the restricted line on $(j+1)D$. [ThickLift](ThickLift.lean) and [ThickAdapted](ThickAdapted.lean) lift local units and obtain frames with transition $1\bmod\mathcal I_D^{j+1}$ from a single generator there. [ThickRestrict](ThickRestrict.lean) gives both restrictions in (4.6).

Use the same test in both systems. The first test permits a different unitary flat comparison at each order. The second fixes the comparison and the generating section $\tau_0$ and asks for a generating lift at each order. Write $\ell_Y$ and $\ell_D$ for the first failed **indices** on $Y_k$ and $(j+1)D$ for either test. [ThickOrders](ThickOrders.lean) and [ThickSections](ThickSections.lean) prove

$
\ell_D\le \ell_Y\le m_{\max}(\ell_D+1)-1,\qquad
\ell_D\le 2\lceil b+1\rceil .
$

The last inequality uses the analytic obstruction in [ProofV7Orders](ProofV7Orders.lean). For the second test $\ell_Y\ge1$. Index $\ell_D=0$ tests extension to $D$ itself, which can already be nonreduced. When $m_{\max}=1$, the two indices agree for each test. The two tests need not be identified. [ProofV7Failure](ProofV7Failure.lean) spells out the failed lift and all the lower orders.

### Local-equation formulation

The earlier local-equation theorems allow a Hausdorff, σ-compact complex manifold `M` with finite-dimensional model `E`. The model carries the compatible real and complex scalar structures. The support $Y$ is compact and nonempty. The statements allow disconnected support. In complex dimension at least two the proofs use the exterior square. The low-dimensional cases of the rank and level statements are covered separately.

- [Equations](Cartier.lean) presents an effective Cartier divisor in a holomorphic line cocycle. It gives the local equations, their transformation rule, their common support and the condition that no defining germ vanishes identically. [Reference](Reference.lean) gives the positive smooth squared lengths of the frames with their transformation rule. The canonical section, its norm and the uniform multiplicity bound are derived. This is a local-equation presentation of the divisor.
- [Kahler.Form](Intrinsic.lean) is a smooth ANNS two-form, real of type $(1,1)$, positive and closed. [Kahler.section_iff](SectionForm.lean) proves that a scalar two-form on the tangent bundle with these coordinate properties admits exactly the same section in the ANNS model. The countable adapted centers are constructed. [VersionSeven.first_obstruction](UniformOrder.lean) accepts this scalar-section formulation directly.
- [Kahler.SmoothPsh](Levi.lean) means smoothness over the reals and a semipositive Levi form. The complex rank is the matrix rank of the polarized form in any complex basis. The hypotheses use the original $\Phi$ on $U\setminus Y$, divergence along $Y$ and the **one-sided** bound $\Phi\le B r_D^{-b}$ there near $Y$. [Kahler.punctured](Punctured.lean) is the neighborhood filter of the set intersected with the complement. Values assigned to $\Phi$ on $Y$ play no role.
- [Assembly.Extension](Assembly.lean) is a family of unit sections of the actual Ueda jet sheaf on the comparison cover, with overlap equations and the specified reduction to $\tau_0$. [Assembly.InfiniteType](JetOrder.lean) quantifies separately at each order, including order zero. The zero-order lift is constructed. Higher lifts restrict to lower ones. No compatible inverse system of lifts is assumed.
- [Equations.uniform_obstruction](UniformOrder.lean) obtains one multiplicity bound before choosing the comparison cover, the metric or the potential. It suffices to have rank at least two arbitrarily close to $Y$. The order bound need not be sharp. Identification with the classical Ueda type of a smooth curve and the cited growth theorems in Theorem 1.3(2) remain separate.

## From the Kähler form to the coefficient identities

Write $\omega=p(A)$ with $A$ positive definite and $p(B)=i\sum B_{j\bar k}dz_j\wedge d\bar z_k$ as in ANNS (95). For $\alpha=p(B)$ and $\gamma=p(C)$ put $P=A^{-1}B$ and $Q=A^{-1}C$. The following identities hold even for complex forms of type $(1,1)$.

$$
\begin{aligned}
 \frac{\alpha^k}{k!}\wedge\frac{\omega^{n-k}}{(n-k)!}
 &= [t^k]\det(I+tP)\,dV_\omega,\\
 \alpha\wedge\omega^{n-1} &=(n-1)!\operatorname{tr}(P)\,dV_\omega,\\
 \alpha\wedge\gamma\wedge\omega^{n-2}
 &= (n-2)!\big(\operatorname{tr}(P)\operatorname{tr}(Q)-\operatorname{tr}(PQ)\big)dV_\omega.
\end{aligned}
$$

The first formula holds for $0\le k\le n$. The next two require $n\ge1$ and $n\ge2$, respectively. [LecturePencil](LecturePencil.lean) proves commutation in the exterior algebra and compares polynomial coefficients after applying arbitrary linear functionals. [LectureDeterminant](LectureDeterminant.lean) starts from ANNS III.1.25 applied to $A(I+tP)$. In the trace identity, varying $A$ also varies the inserted form, which contributes the subtraction of $\operatorname{tr}(PQ)$. [LectureMatrix](LectureMatrix.lean) recovers the divided products. [EdgeRadialTop](EdgeRadialTop.lean) restores the factorials for the real densities used in the integrals.

[LectureMinors](LectureMinors.lean) shows how to read every $k$-row, $k$-column minor of $B$ from $\alpha^k/k!$. [LecturePower](LecturePower.lean) combines this with the rank criterion from Oka to prove $\alpha^k=0$ exactly when $\operatorname{rank} B<k$. The single top coefficient tests the **square** when the matrix is semipositive. [LectureSquareTest](LectureSquareTest.lean) checks the cancellation for $\operatorname{diag}(1,1,-1/2)$ with the identity metric in dimension three. Its square is nonzero although the top coefficient vanishes.

Use $d^c u(v)=-du(iv)/(4\pi)$ and $dV_\omega=\omega^n/n!$. For a real $(1,1)$-form $\alpha$, take a unitary frame diagonalizing it, with eigenvalues $\lambda_i$. Write $b_j=\beta(e_j,ie_j)$ for the diagonal of another real $(1,1)$-form in this same frame. Then

$$
\begin{aligned}
\alpha\wedge\omega^{n-1}&=(n-1)!\sum_i\lambda_i\,dV_\omega,\\
\beta\wedge\alpha\wedge\omega^{n-2}&=(n-2)!\sum_{i\ne j}\lambda_i b_j\,dV_\omega,\\
\alpha^2\wedge\omega^{n-2}&=(n-2)!\sum_{i\ne j}\lambda_i\lambda_j\,dV_\omega.
\end{aligned}
$$

The sum is over ordered pairs. No simultaneous diagonalization is required. [Total](Total.lean) uses the ANNS exterior product of continuous alternating forms in the direct sum by degree. [Cells](Cells.lean), [Hermitian](Hermitian.lean) and [Type11](Type11.lean) identify the matrix convention and the eigenbasis. [TopDegree](TopDegree.lean) proves the identities of forms. [TangentWedge](TangentWedge.lean) transports them to the actual tangent space and proves `square_zero_iff` for a semipositive Levi form.

[Quadratic](Quadratic.lean) and [Calibration](Calibration.lean) check the scale independently. For $u(z)=\pi\sum_i |z_i|^2$ in linear coordinates, $dd^c u=\omega$ for the standard form, so the last coefficient is $n!$. The theorem `Kahler.Constant.dimension_two` checks the value $2$ on $\mathbb C^2$.

## Using the ANNS Chapter III definitions

The following imports in the prepared workspace expose the theorem, the normalized coefficients and the boundary argument.

```lean
import Bridges.ProofV7Statement
import Bridges.EdgeRigidity
import Bridges.LectureCriterion
import Bridges.LectureLimit
import Bridges.LectureIdentity

open DivisorNeighborhoods

#check VersionSeven.theorem_1_3_1_on_complement
#check VersionSeven.theorem_1_3_1_local
#check VersionSeven.localForms_v7
#check VersionSeven.localForms_and_mass
#check VersionSeven.lemma_4_1_primitive
#check VersionSeven.lemma_4_1_from_power
#check Lecture.Line.paired_sections
#check Primitive.WithOrder.smoothD
#check VersionSeven.theorem_1_3_1_over
#check VersionSeven.finite_type_near
#check VersionSeven.obstruction_radial
#check VersionSeven.corollary_4_3_local
#check VersionSeven.lemma_4_1_over
#check VersionSeven.lemma_4_2_over
#check VersionSeven.localForms_near
#check VersionSeven.localForms_over
#check VersionSeven.rigidity_over
#check Lecture.divided_powers
#check Lecture.matrix_mixed
#check Lecture.real_mixed_form
#check Lecture.form_power_iff
#check Lecture.radial_test_iff
#check Lecture.constraint_iff_truncations
#check VersionSeven.theorem_1_3_1_v7
#check VersionSeven.theorem_1_3_1_Pic
#check VersionSeven.theorem_1_3_1_sheaf
#check VersionSeven.corollary_4_3_at_order
#check VersionSeven.equation_4_17_ANNS
#check Lecture.disc_iff
#check Lecture.chart_mean
#check VersionSeven.theorem_1_3_1_ANNS
#check VersionSeven.lemma_4_1_ANNS
#check VersionSeven.lemma_4_2_ANNS
#check VersionSeven.corollary_4_3_ANNS
#check Lecture.chart_integrand
#check Lecture.equation_2_2
```

[LectureTheorem](LectureTheorem.lean) starts with a pure-dimensional ANNS atlas, a metric satisfying `Fundamental.Metric.Kahler`, and the ordinary matrix of mixed Wirtinger derivatives of the given real function. It uses the same local equations, reference coefficients and comparison generator as in v7. The proof uses one finite-order extension and one fixed truncation. The comparison generator stays fixed when the order changes.

1. [LectureMetric](LectureMetric.lean) and [LectureKahler](LectureKahler.lean) identify the ANNS fundamental form, its tangent evaluation and the equation $g(v,w)=\omega(v,Jw)$. The lecture's Kähler condition, for a metric or a positive form, is equivalent to `Kahler.IsKahlerSection`.
2. [CenteredBounds](CenteredBounds.lean) transfers the two operator bounds of (4.5) between charts with unchanged constants. [ScaledMetric](ScaledMetric.lean) returns a smooth metric in the original holomorphic frames. [LectureBounds](LectureBounds.lean) tests (4.5) on the real unit ball of the ANNS metric, including all pairs of vectors for the curvature.
3. [LectureMass](LectureMass.lean) gives both lemmas with the same type of metric. The second lemma constructs a unique volume measure and proves vanishing of the integral of the relative top coefficient, integrability, pointwise vanishing of the ANNS exterior square with its background power, and the rank bound. [LectureCutoff](LectureCutoff.lean) applies this to the fixed truncation and recovers the original Hessian in the high region.
4. [LectureLevi](LectureLevi.lean) identifies positivity and complex rank. By [LectureTheorem](LectureTheorem.lean), a nonzero exterior square arbitrarily close to the support already suffices for a uniform bound on the first obstruction. For Corollary 4.3 the Stokes argument gives the tangential vanishing. [LectureTangent](LectureTangent.lean) and [LectureLevels](LectureLevels.lean) then prove `LeviLeaf.SmoothHypersurface`, `LeviLeaf.Flat` and `LeviLeaf.Involutive` for the actual high regular levels in all admitted charts.

### Disc and line tests

[DiscTaylor](DiscTaylor.lean), [DiscCircle](DiscCircle.lean) and [DiscMean](DiscMean.lean) evaluate the defect of the circular mean for a real $C^2$ function. [DiscSubharmonic](DiscSubharmonic.lean) proves that the ANNS subharmonicity predicate on the disc is equivalent to nonnegativity of the mathlib Laplacian. It applies the circle inequality to $f+\varepsilon |z|^2$ on a fixed disc before sending $\varepsilon$ to zero.

[DiscLevi](DiscLevi.lean) and [DiscTest](DiscTest.lean) give the holomorphic chain rule and the line criterion. For a disc $\gamma$ with $\gamma(0)=x$ and velocity $v$ in a holomorphic chart, the limit

$$
\lim_{r\downarrow0}\frac{M_r(f\circ\gamma)-f(x)}{r^2}
=\frac14\Delta(f\circ\gamma)(0)
=\operatorname{Re}\mathcal L_f(x;v,v)
=\pi\,dd^c f_x(v,iv)
$$

uses the ANNS convention for the Levi pairing. [LectureMeans](LectureMeans.lean) takes circular means on a single diagonalizing frame. Dividing the above defects by $\pi$ gives the trace, mixed and square formulas in the limit, including the actual relative coefficient of Lemma 4.2 in every admitted chart.

### From the ANNS exterior algebra to the real integral

[LectureExterior](LectureExterior.lean) maps the coordinate differentials in `Bidegree.Alg` to their alternating representatives. [LectureDegree](LectureDegree.lean) proves injectivity in bidegree $(n,n)$. [LectureHessian](LectureHessian.lean) compares evaluation of the ANNS differential field $dd^c u$ with both the complex Hessian and the real two-form used for Stokes. [LectureWedge](LectureWedge.lean) proves all three top-degree formulas above inside `Bidegree.Alg`.

For the Hermitian matrix $A$ of ANNS, the form is $i\sum A_{j\bar k} dz_j\wedge d\bar z_k$ and the real metric is $2\operatorname{Re}h_A$. Thus the matrix of $dd^c u$ is $L_u/(2\pi)$ for the Wirtinger Hessian $L_u$. Write $V_{\mathbb C}$ for `Bidegree.volume` and $V_{\mathbb R}$ for `Bidegree.orientedVolume`. The precise conversion is

$$
dV_\omega=(\det A)V_{\mathbb C}
=2^n(\det A)V_{\mathbb R},\qquad
V_{\mathbb R}=\bigwedge_{j=1}^n(dx_j\wedge dy_j).
$$

[LectureVolume](LectureVolume.lean) proves that the coefficient in Lemma 4.2 equals the ANNS density divided by $\det A$ pointwise, before integration. [LectureCharts](LectureCharts.lean) proves the same formula in every admitted chart. Both numerator and denominator transform by $|\det J|^2$. For $A=I/2$ and $u=\pi\sum_j|z_j|^2$ in dimension two, [LectureQuadratic](LectureQuadratic.lean) checks the coefficients $1/2$ relative to $V_{\mathbb C}$ and $2$ relative to $V_{\mathbb R}$.

[ExteriorNorm](ExteriorNorm.lean) and [RealAxes](RealAxes.lean) prove (2.2) with the exterior norm calculated on a real orthonormal basis. [LectureIdentity](LectureIdentity.lean) proves this identity for **any** real ANNS element of type $(1,1)$, including indefinite forms, using $B_\omega=\omega^{n-2}/(n-2)!$. It also proves the nonpositive sign and the equality case for primitive forms. The analytic estimates of §2 are separate.

### The measure and the boundary integral

[LectureInterleave](LectureInterleave.lean) and [LectureOrientation](LectureOrientation.lean) justify the real volume and the orientation for the interleaved real and imaginary axes. [LectureRealCharts](LectureRealCharts.lean), [LocalTests](LocalTests.lean), [LectureMeasure](LectureMeasure.lean) and [LectureBorel](LectureBorel.lean) identify the volume by Borel sets in every admitted chart. In those coordinates its density is $2^n\operatorname{Re}\det A$ against ordinary Lebesgue measure.

[LectureIntegration](LectureIntegration.lean) and [LectureSquareIntegral](LectureSquareIntegral.lean) transfer integrals, positive parts and integrability on Borel pieces. The coefficient integral is proved before the vanishing result. [LecturePieces](LecturePieces.lean) supplies a finite disjoint subdivision and reassembles the integral. [LectureBoundary](LectureBoundary.lean) and [LectureLimit](LectureLimit.lean) express (4.3) and (4.17) with these pieces. The common limit takes values in the extended nonnegative reals until the estimates prove vanishing.

## How the proof obtains the former LocalForms inputs

[Reduction.LocalForms](Reduction.lean) is an intermediate structure. The following theorems construct it, with each geometric choice made in the proof. [CollarV7Forms](CollarV7Forms.lean) first fixes an outer collar, an inner compact set and the common integration model, even before the smooth potential is given. For each potential one lower threshold suffices for all the metrics and cutoffs. [CollarV7Read](CollarV7Read.lean) gives the signed identities on **every** compact band. [CollarV7Uniform](CollarV7Uniform.lean) extracts the inequalities from the same local data. [ProofV7Integrals](ProofV7Integrals.lean) and [ProofV7Rigidity](ProofV7Rigidity.lean) use the corrected metric to obtain zero mass and the two pointwise equations above a common level.

The earlier implication in [EdgeOverPicard](EdgeOverPicard.lean) uses [EdgeAbove](EdgeAbove.lean), [EdgeTail](EdgeTail.lean) and [EdgeOpenMass](EdgeOpenMass.lean). It evaluates the uniform band estimates built from those same top coefficients.

| Given | Proved |
| --- | --- |
| An ANNS Kähler form, a relatively compact domain, a continuous bundle section defining the support, a smooth potential on the puncture with Levi form supported away from the outside | [Lecture.geometric_localForms](EdgeGeneral.lean) gives the unique volume and the data for every continuous metric with smooth log weight off the zero set. |
| A smooth potential vanishing near the outside and the effective divisor | [VersionSeven.localForms_over](EdgeOverData.lean) uses the actual pullback of the ANNS Cartier twist, its canonical section and **all** smooth Hermitian metrics on this open set. Regularity of the logarithmic weight is automatic. |
| A smooth potential on a punctured neighborhood, before a domain or outer collar is specified | [VersionSeven.localForms_near](EdgeTail.lean) finds one relatively compact neighborhood and works for every sufficiently high smooth lower truncation, every ambient metric and every smooth admissible cutoff. |

The exact witness is [HasLocalForms](BandRealization.lean). It includes the oriented real charts, exterior calculus, measure, a level with its pointwise evaluations and the witnesses for the length and eigenvalue conditions. The auxiliary sets `d.U y` can all equal the entire ambient space, with the original chart source condition retained. [BandLevels](BandLevels.lean) and [BandLocal](BandLocal.lean) prove the spectral and coordinate identities for the same level. [LectureModelMatrices](LectureModelMatrices.lean) supplies the four matrices in the point chart. Here is how the other constructions fit together.

| Former input | Construction |
| --- | --- |
| Ring, differentiation and integration by parts | [Total](Total.lean), [GermDerivative](GermDerivative.lean), [Subcalculus](Subcalculus.lean), [Transform](Transform.lean) and [Conjugate](Conjugate.lean) build the graded calculus from smooth local representatives, including the conjugate differential. |
| Global realization and Stokes rules | [Domain](Domain.lean), [Primitives](Primitives.lean), [PrimitiveC](PrimitiveC.lean), [Representation](Representation.lean) and [Stokes](Stokes.lean) use ANNS compact Stokes. Coefficients are compared on chart targets. The functional agrees with integration on the compactly supported forms used in the proof. |
| Orientation, finite volume and positive measure on open sets | [OrientedDomain](OrientedDomain.lean) and [ChartVolume](ChartVolume.lean) glue the positive chart densities over a relatively compact region. [CrossCharts](CrossCharts.lean), [VolumeTransport](VolumeTransport.lean) and [UniqueVolume](UniqueVolume.lean) prove independence of the atlas and uniqueness by integration of compactly supported test functions. |
| Weight, truncation and support | [FunctionForms](FunctionForms.lean), [TruncatedLevi](TruncatedLevi.lean), [Supports](Supports.lean), [OuterSupport](OuterSupport.lean) and [Levels](Levels.lean) construct the level forms and the compact sets needed by the cutoff argument. Vanishing near the outer boundary suffices. |
| Length, diagonal frames and moving-band estimates | [KahlerMetric](KahlerMetric.lean), [Pointwise](Pointwise.lean) and [SmallMetric](SmallMetric.lean) give the unit-vector bounds and the two separate choices of eigenframe. [MetricMass](MetricMass.lean) derives the integrated estimates. |
| Continuity, positivity and rank | [Geometric](Geometric.lean), [LeviRank](LeviRank.lean), [WedgeMass](WedgeMass.lean) and [FluxIntegral](FluxIntegral.lean) obtain continuity from the smooth top coefficient, so the eigenvectors need no continuous selection. The proof first uses a nonnegative integral, allowing infinite mass before applying the estimates. |

### The primitive of Lemma 4.1

[ThickGluing](ThickGluing.lean) takes just one comparison on $qD$ for $q=2\mu+1$. [PrimitiveV7All](PrimitiveV7All.lean) also starts from $Y_k$ with $k+1\ge m_{\max}q$. The metric can be kept unchanged outside a compact set in any prescribed open neighborhood. The primitive construction alone works for every $q\ge1$.

1. [PrimitiveV7Factor](PrimitiveV7Factor.lean) and [PrimitiveV7Choice](PrimitiveV7Choice.lean) compare local potentials. Their antiholomorphic differentials agree on overlaps near $Y$. [PrimitiveV7Patch](PrimitiveV7Patch.lean) glues the forms, so derivatives of a pointwise choice of indices never enter.
2. [PrimitiveV7Order](PrimitiveV7Order.lean) and [PrimitiveV7Derivative](PrimitiveV7Derivative.lean) give $\eta_q=w^q\beta$ with smooth $\beta$ in each original equation $w$, and $d\eta_q=q w^{q-1}dw\wedge\beta+w^q d\beta$. No submersion condition on $w$ is used.
3. [PrimitiveV7Chern](PrimitiveV7Chern.lean) and [PrimitiveV7Divisor](PrimitiveV7Divisor.lean) identify the actual Chern form with $(2\pi)^{-1}d(\eta_q+\overline{\eta_q})$ **near** $Y$. The primitive extends with compact support. The identity is local even when the metric is global. [PrimitiveV7Over](PrimitiveV7Over.lean) restricts it by the tangent map of the open inclusion.
4. [ProofV7Prepared](ProofV7Prepared.lean) gives one corrected metric on the local ANNS line before the reference radius is chosen. The constants may depend on that radius. The transgression of two Chern forms is a separate identity on the whole neighborhood.

### Local metrics and integration by parts

[EdgeWeil](EdgeWeil.lean), [EdgePullLine](EdgePullLine.lean) and [EdgeOverSection](EdgeOverSection.lean) use the canonical section of the genuine twist. [EdgeFiber](EdgeFiber.lean) and [EdgeLocalNorm](EdgeLocalNorm.lean) construct the compatible normed fibers. In passing from the ANNS convention to the mathlib inner product, the two arguments are interchanged. [EdgeChern](EdgeChern.lean) and [EdgeCharts](EdgeCharts.lean) identify normalized curvature in holomorphic frames. [EdgeOverBound](EdgeOverBound.lean) proves that the curvature bound on complex lines suffices for all three estimates in (4.5). It uses smoothness of the reference metric, compactness and [polarization](EdgePolar.lean). In particular it uses no lower bound for the derivative of a defining equation. [Lemma 4.1](EdgeOverPicard.lean) only requires a Hermitian background for these estimates. It gives zero curvature on the support and an explicit real de Rham primitive for the difference of curvatures.

[LectureLevelMatrices](LectureLevelMatrices.lean) expresses all eight coefficients in terms of the metric, the Hessians of $u$ and $\psi$, and the matrix of $d\psi\wedge d^c\psi$. [LectureMatrixStokes](LectureMatrixStokes.lean) and [LectureIntegrations](LectureIntegrations.lean) prove the three signed integral identities and integrability of the terms before applying positivity or a growth bound. [LectureFirstTransfer](LectureFirstTransfer.lean) allows the limiting mass in (4.9) to be infinite at this stage.

[BandInequalities](BandInequalities.lean) keeps $\nu(A_s)$, the volume of the moving band, in the estimates. With $M(s)=1+\sup_{A_s}u$ on nonempty bands and $M(s)=1$ on empty bands,

$$
G_\mu(s)\le 2C^2 M(s)^2 e^{-(\mu-1)s}\nu(A_s)
\le 2C^2 B^2 e^{(b+1-\mu)s}\nu(A_s).
$$

The finite volume and escape of the bands imply $\nu(A_s)\to0$, so [BandZero](BandZero.lean) gives zero mass for $\mu\ge b+1$. [EdgeUpper](EdgeUpper.lean) handles a one-sided power bound even when $u$ has no lower bound near $Y$. At any fixed point, choose a lower truncation that is affine there and near the outer boundary. This latter step requires $u$ to be pluriharmonic and bounded below near the outside. The zero collar of v7 suffices. [EdgeOverMass](EdgeOverMass.lean) proves the mass, rank and higher-power conclusions on the domain, including every admitted chart.

### Varying the truncation

Write $H=dd^cu$ and $R=du\wedge d^cu$. [EdgeChain](EdgeChain.lean) proves the identity

$$
 (dd^c(f\circ u))^2=(f'(u))^2 H^2+2 f'(u) f''(u) R\wedge H.
$$

At a fixed point, vanishing of this square for every translated lower truncation is equivalent to $H^2=R\wedge H=0$. [EdgeConstraint](EdgeConstraint.lean) also proves equivalence to rank at most one for every smooth real reparametrization. With the zero collar of Lemma 4.2, [EdgeRigidity](EdgeRigidity.lean) gives both equations throughout the punctured domain.

In the semipositive case [EdgeRadialTrace](EdgeRadialTrace.lean) and [EdgeRadialTop](EdgeRadialTop.lean) test the radial wedge by one top coefficient. At a regular point this gives $H=\lambda R$ for a unique $\lambda\ge0$ by [EdgeNormal](EdgeNormal.lean). At a critical point $R=0$ automatically and the square test remains essential. [EdgeRadialHigh](EdgeRadialHigh.lean) obtains the two equations at high points from a single finite-order flatness assumption. For the [resulting obstruction](EdgeRadialPicard.lean), in each punctured neighborhood and above each threshold it suffices to find a point where at least one equation fails. No divergence along the whole support is needed.

### The boundary argument of Corollary 4.3

[BoundaryAtlas](BoundaryAtlas.lean) uses the ANNS submersion coordinates and the outward orientation of $\{u<t\}$. [SublevelStokes](SublevelStokes.lean) applies Stokes to a compactly supported auxiliary form that agrees with $d^cu\wedge dd^cu\wedge\omega^{n-2}$ on the level. [FluxLevel](FluxLevel.lean) identifies the boundary integral with the scalar integral for the unique measure. [DNFSDensity](DNFSDensity.lean) computes the face density. Its sign comes from a positive normal factor times the trace of the Levi form on the complex tangent space.

[FixedLevels](FixedLevels.lean) and [RegularNeighborhood](RegularNeighborhood.lean) use one fixed truncation in dimension at least two. They pass to a smaller neighborhood with the same sufficiently high levels. [LevelSlice](LevelSlice.lean) gives local smooth hypersurface coordinates. [Tangential](Tangential.lean) also supplies an independent argument with moving truncation heights for the pointwise assertion `VersionSeven.rank_near`.

[FlatValues](FlatValues.lean), [ScalarSard](ScalarSard.lean) and [RegularValues](RegularValues.lean) prove the smooth scalar Sard theorem used here. Critical values have Hausdorff dimension zero. The proof treats the flat stratum by arbitrarily high order estimates and uses submersion coordinates to reduce the dimension on the other strata. [Superlevels](Superlevels.lean) and [LectureBasis](LectureBasis.lean) construct a strictly increasing sequence of regular values tending to infinity, with nested superlevel neighborhoods and compact Levi-flat frontiers. The statements do not require connected frontiers.

[FiniteLevels](FiniteLevels.lean) gives the fixed-height argument at a specified finite order. By [LectureCriterion](LectureCriterion.lean) an isomorphism at order $m_{\max}(2\mu+1)-1$ for a single $\mu>b+1$ gives all these conclusions.

## Earlier geometric steps and other sections

[Gluing.lemma_4_1](MetricLemma.lean) constructs the metric from a single extension at order $m(2\mu+1)-1$, for $\mu\geq 1$. It gives a smooth positive rescaling of the ANNS reference metric. The curvature is smooth and closed in charts, vanishes on the center and transforms as a two-form. The estimates in (4.5) use one pair of constants on a fixed finite family of charts. The differential and curvature estimates apply to all vectors of background length at most one.

| v7 | Lean file | Scope |
| --- | --- | --- |
| Definition of type | [Flat](Flat.lean) | Extend the locally constant unitary cocycle to a finite ambient refinement, form the comparison transitions and transport the given identification to a generator of the zero jet. |
| Lemma 4.1 | [Jet](Jet.lean) | Use actual sections and stalks of the Ueda jet sheaf. Lift units on a finite cover and control their overlap error modulo the divisor ideal power. |
| (4.6) | [Germs](Germs.lean) and [Comparison](Comparison.lean) | Identify the reduced vanishing ideal with a radical by Oka's analytic Nullstellensatz. Use ANNS III.1.33 and III.1.38 and transport the ideal inclusions to the jet stalks. [Multiplicity](Multiplicity.lean) and [DivisorData](DivisorData.lean) derive a uniform bound from nonzero defining germs and compactness. |
| Lemma 4.1 | [Weights](Weights.lean) | The lifted transitions have local logarithms divisible by $w^{2\mu+1}$. Prove the metric transformation law, divisibility of the antiholomorphic differential and equality of its coefficients on overlaps in a common chart. |
| Lemma 4.1 | [Patching](Patching.lean) and [Gluing](Gluing.lean) | Build the normalized cocycle and a smooth partition on a closed neighborhood. The logarithmic correction agrees with the local metric there and preserves the reference metric outside the supports. |
| Lemma 4.1 | [Coordinates](Coordinates.lean), [Connection](Connection.lean) and [Across](Across.lean) | Pull the holomorphic germs back to coordinates, form $\eta=-i\bar\partial F$, identify the normalized curvature with $dd^c\psi$ off the center and verify extension and coordinate changes. |
| (4.5), (4.11) | [Curvature](Curvature.lean) | Bound the real exterior derivative of the factored one-forms and the derivative of the logarithmic weight on compact chart pieces. The curvature bound also holds where $dw$ vanishes. |
| (4.5), (4.11) | [ManifoldMetric](ManifoldMetric.lean), [ReferenceBounds](ReferenceBounds.lean) and [MetricLemma](MetricLemma.lean) | Use finite subcovers and compact comparison to obtain uniform estimates from the glued metric. |
| (4.12)–(4.15) | [Coefficients](Coefficients.lean) and [UnitAxes](UnitAxes.lean) | Bound the cutoff derivatives, derive the wedge estimates from frame identities and control all three transferred integrands with a common constant. |
| (4.5), (4.16) | [Metric](Metric.lean) | Apply ANNS compact Hermitian comparison to section norms, prove invariance of the exponent set and control the moving bands. |
| (2.4), §4, Corollary 4.3 | [Stokes](Stokes.lean) | Apply ANNS compact and boundary Stokes theorems. The geometric identification for §4 is given above. |
| Lemma 3.1 | [Tube](Tube.lean) | Use the ANNS tubular neighborhood theorem. Given a trivialized normal form, obtain connected compact high levels and a neighborhood basis. The Levi sign is an additional input. |

Other open work includes the analytic steps of §2, the surface family of §3, and the cited results of Ueda and Koike–Ogawa.

## Reproduce the optional build

Use Lean `v4.37.0-rc1`, Python 3.10 or newer and Linux or WSL. Both input trees are read only. The ANNS repository includes all the required Oka modules. This repository contains no copies of the external sources.

| Flag | Input | Imported modules |
| --- | --- | ---: |
| `--anns` | [ANNS v0.60.0](https://github.com/takayuki-koike-math/anns-lean/tree/c6c6ddde3e0459504fa86a7c6a89aad15d188898), including `ANNS/ChapterIII` and [Oka](https://github.com/takayuki-koike-math/anns-lean/tree/c6c6ddde3e0459504fa86a7c6a89aad15d188898/Oka) | 633 + 868 from Chapter III + 974 from Oka |
| `--ueda` | [Ueda round 84](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/tree/0409621b26163ebdd4a39d6f710a0d99fa247510), containing `LeanProjects` | 177 + 31 from SiegelMajorant |

The same 2475 ANNS and Oka source files also match [ANNS v0.59.0](https://github.com/takayuki-koike-math/anns-lean/tree/74277f08f926008b2a9e01b71826a7764e7a5c32). Other parts of the source trees may differ.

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

The [core audit](../Audit.lean) inspects 38 declarations. The [additional audit](Audit.lean) displays 305 types and inspects the axiom dependencies of 1,288 more declarations. The expected axiom sets are subsets of `propext`, `Classical.choice` and `Quot.sound`. Check the hypotheses in the types as well. Lake may replay linter warnings in upstream dependencies.

For an additional kernel check, run `lake env leanchecker -v --fresh Bridges.Audit` in the same verification workspace after the build. This replays the declarations including the imported dependencies. Allow considerably more time than for the two axiom audits.
