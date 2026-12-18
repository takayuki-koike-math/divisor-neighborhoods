# Theorem 1.3(1) on a Kähler neighborhood

This optional build extends the [mathlib core](../README.md) using ANNS, Oka and the Ueda linearization library. The default `lake build` in the repository root only requires mathlib.

## Where to start

All theorem names are under `DivisorNeighborhoods`. In the verification workspace, `import Bridges.Corollary43`, `import Bridges.Equation417` and `import Bridges.UniformOrder` expose the main statements.

| Question | Lean entry point |
| --- | --- |
| Does the growth and rank hypothesis exclude infinite type? | [VersionSeven.theorem_1_3_1](VersionSeven.lean) works for the prescribed comparison generator. `from_flat_structure` constructs the common refinement, the extension of the unitary cocycle and the generator corresponding to the given identification. |
| How high an order is needed? | [VersionSeven.first_obstruction](UniformOrder.lean) bounds the first failure by $m(2\mu+1)-1$ for every integer $\mu>b+1$. [Assembly.extension_iff_lt](JetOrder.lean) characterizes all orders admitting an extension. |
| Which integral vanishes? | [VersionSeven.lemma_4_2](Lemma42.lean) constructs the unique Kähler measure and proves vanishing of both the nonnegative and ordinary real integrals. [Kahler.Form.ZeroMass](KahlerVolume.lean) includes integrability, pointwise vanishing of the exterior square with its background factor, and rank at most one. |
| Why does the boundary integral agree with the bulk? | [VersionSeven.equation_4_3](Equation43.lean) proves the formula at **each positive regular value**, with a unique boundary integral. [VersionSeven.equation_4_17](Equation417.lean) gives the common limit and vanishing under the small-curvature hypothesis. |
| What happens without the rank hypothesis? | [VersionSeven.corollary_4_3](Corollary43.lean) constructs a relatively compact neighborhood on whose punctured part the rank is at most one. Every sufficiently large regular level is nonempty, compact, smooth of real codimension one and Levi-flat. |

### Inputs and conventions

The ambient manifold `M` is the Kähler neighborhood after the initial shrinking in §4. It is a Hausdorff, σ-compact complex manifold with finite-dimensional model `E`. The model carries the compatible real and complex scalar structures. The support $Y$ is compact and nonempty. The statements allow disconnected support. In complex dimension at least two the proofs use the exterior square. The low-dimensional cases of the rank and level statements are covered separately.

- [Equations](Cartier.lean) presents an effective Cartier divisor in a holomorphic line cocycle. It gives the local equations, their transformation rule, their common support and the condition that no defining germ vanishes identically. [Reference](Reference.lean) gives the positive smooth squared lengths of the frames with their transformation rule. The canonical section, its norm and the uniform multiplicity bound are derived. This is a local-equation presentation of the divisor.
- [Kahler.Form](Intrinsic.lean) is a smooth ANNS two-form, real of type $(1,1)$, positive and closed. [Kahler.section_iff](SectionForm.lean) proves that a scalar two-form on the tangent bundle with these coordinate properties admits exactly the same section in the ANNS model. The countable adapted centers are constructed. [VersionSeven.first_obstruction](UniformOrder.lean) accepts this scalar-section formulation directly.
- [Kahler.SmoothPsh](Levi.lean) means smoothness over the reals and a semipositive Levi form. The complex rank is the matrix rank of the polarized form in any complex basis. The hypotheses use the original $\Phi$ on $U\setminus Y$, divergence along $Y$ and the **one-sided** bound $\Phi\le B r_D^{-b}$ there near $Y$. [Kahler.punctured](Punctured.lean) is the neighborhood filter of the set intersected with the complement. Values assigned to $\Phi$ on $Y$ play no role.
- [Assembly.Extension](Assembly.lean) is a family of unit sections of the actual Ueda jet sheaf on the comparison cover, with overlap equations and the specified reduction to $\tau_0$. [Assembly.InfiniteType](JetOrder.lean) quantifies separately at each order, including order zero. The zero-order lift is constructed. Higher lifts restrict to lower ones. No compatible inverse system of lifts is assumed.
- [Equations.uniform_obstruction](UniformOrder.lean) obtains one multiplicity bound before choosing the comparison cover, the metric or the potential. It suffices to have rank at least two arbitrarily close to $Y$. The order bound need not be sharp. Identification with the classical Ueda type of a smooth curve and the cited growth theorems in Theorem 1.3(2) remain separate.

## From the Kähler form to the coefficient identities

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

## How the proof obtains the former LocalForms inputs

[Reduction.LocalForms](Reduction.lean) is retained as an intermediate interface. [Kahler.Model.localForms](Geometric.lean) and `localForms_of_vanish` construct it. [Kahler.Domain.model](Realization.lean) constructs the model in turn. The statements in [VersionSeven](VersionSeven.lean) require neither of these inputs.

| Former input | Construction |
| --- | --- |
| Ring, differentiation and integration by parts | [Total](Total.lean), [GermDerivative](GermDerivative.lean), [Subcalculus](Subcalculus.lean), [Transform](Transform.lean) and [Conjugate](Conjugate.lean) build the graded calculus from smooth local representatives, including the conjugate differential. |
| Global realization and Stokes rules | [Domain](Domain.lean), [Primitives](Primitives.lean), [PrimitiveC](PrimitiveC.lean), [Representation](Representation.lean) and [Stokes](Stokes.lean) use ANNS compact Stokes. Coefficients are compared on chart targets. The functional agrees with integration on the compactly supported forms used in the proof. |
| Orientation, finite volume and positive measure on open sets | [OrientedDomain](OrientedDomain.lean) and [ChartVolume](ChartVolume.lean) glue the positive chart densities over a relatively compact region. [CrossCharts](CrossCharts.lean), [VolumeTransport](VolumeTransport.lean) and [UniqueVolume](UniqueVolume.lean) prove independence of the atlas and uniqueness by integration of compactly supported test functions. |
| Weight, truncation and support | [FunctionForms](FunctionForms.lean), [TruncatedLevi](TruncatedLevi.lean), [Supports](Supports.lean), [OuterSupport](OuterSupport.lean) and [Levels](Levels.lean) construct the level forms and the compact sets needed by the cutoff argument. Vanishing near the outer boundary suffices. |
| Length, diagonal frames and moving-band estimates | [KahlerMetric](KahlerMetric.lean), [Pointwise](Pointwise.lean) and [SmallMetric](SmallMetric.lean) give the unit-vector bounds and the two separate choices of eigenframe. [MetricMass](MetricMass.lean) derives the integrated estimates. |
| Continuity, positivity and rank | [Geometric](Geometric.lean), [LeviRank](LeviRank.lean), [WedgeMass](WedgeMass.lean) and [FluxIntegral](FluxIntegral.lean) obtain continuity from the smooth top coefficient, so the eigenvectors need no continuous selection. The proof first uses a nonnegative integral, allowing infinite mass before applying the estimates. |

### The boundary argument of Corollary 4.3

[BoundaryAtlas](BoundaryAtlas.lean) uses the ANNS submersion coordinates and the outward orientation of $\{u<t\}$. [SublevelStokes](SublevelStokes.lean) applies Stokes to a compactly supported auxiliary form that agrees with $d^cu\wedge dd^cu\wedge\omega^{n-2}$ on the level. [FluxLevel](FluxLevel.lean) identifies the boundary integral with the scalar integral for the unique measure. [DNFSDensity](DNFSDensity.lean) computes the face density. Its sign comes from a positive normal factor times the trace of the Levi form on the complex tangent space.

[FixedLevels](FixedLevels.lean) and [RegularNeighborhood](RegularNeighborhood.lean) use one fixed truncation in dimension at least two. They pass to a smaller neighborhood with the same sufficiently high levels. [LevelSlice](LevelSlice.lean) gives local smooth hypersurface coordinates. The statement concerns every sufficiently high **regular** value and does not assert a Sard theorem. [Tangential](Tangential.lean) also supplies an independent argument with moving truncation heights for the pointwise assertion `VersionSeven.rank_near`.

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
| `--anns` | [ANNS v0.55.0](https://github.com/takayuki-koike-math/anns-lean/tree/2a9e5f11f6cc0aded3144e4ce6e7743c00db2b62), including `ANNS/ChapterIII` and [Oka](https://github.com/takayuki-koike-math/anns-lean/tree/2a9e5f11f6cc0aded3144e4ce6e7743c00db2b62/Oka) | 208 + 20 from Chapter III + 49 from Oka |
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

The [core audit](../Audit.lean) inspects 23 declarations. The [additional audit](Audit.lean) displays 42 theorem types and inspects the axiom dependencies of 294 more declarations. The expected axiom sets are subsets of `propext`, `Classical.choice` and `Quot.sound`. Check the hypotheses in the types as well. Lake may replay linter warnings in upstream dependencies.

For an additional kernel check, run `lake env leanchecker -v --fresh Bridges.Audit` in the same verification workspace after the build. This replays the declarations including the imported dependencies. Allow considerably more time than for the two axiom audits.
