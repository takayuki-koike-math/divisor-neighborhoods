# Manifold proofs for version 7

All names below are relative to `DivisorNeighborhoods`. [Audit.lean](Audit.lean) imports the theorem and the calculations in the ANNS exterior algebra.

## Theorem 1.3(1)

[ProofV7Statement.lean](ProofV7Statement.lean) states `VersionSeven.theorem_1_3_1_v7`. The data include a complex manifold of dimension at least two, an effective nonzero divisor $D$ with compact connected support $Y$, a Kähler neighborhood of $Y$, the flat extension on an open cover and a fixed generator $\tau_0$ of the comparison line on $Y$. The argument in Lean starts with the choice of flat extension made in §4.

The function $\Phi$ is smooth and plurisubharmonic on $U\setminus Y$, tends to infinity at $Y$, has complex Hessian of rank at least two and satisfies the upper growth estimate for the norm of the canonical section of $[D]$. The smooth reference metric enters through that norm. The positive exponent $b$ of the paper is called `β` in Lean.

The conclusion is that for some $m\ge 1$ no generating section on $Y_m$ restricts to $\tau_0$. The comparison line and restriction map occur explicitly in [OpenCriterion.lean](OpenCriterion.lean). In the contradiction argument, infinite type supplies a lift at each order. Lifts at different orders need only restrict to the prescribed section on $Y$.

## Proof in manuscript order

- **Equation (4.6) and Lemma 4.1.** [WeilCofinal](WeilCofinal.lean) gives the inclusions of powers of ideals. In [OpenCriterion](OpenCriterion.lean), `VersionSeven.lemma_4_1_v7` takes $q=2\mu+1$ and restricts the chosen section to $qD$ via [LineDivisor](LineDivisor.lean). [ThickAdapted](ThickAdapted.lean) and [ThickMetric](ThickMetric.lean) pass to adapted frames and construct the corrected metric. The primitive identity holds near $Y$. The two bounds of (4.5) concern the same metric.
- **Lemma 4.2.** [OpenVanishing](OpenVanishing.lean) applies [`VersionSeven.lemma_4_2`](Lemma42.lean) with $\mu>b+1$. The two truncations have distinct roles. The lower truncation makes the function zero near the outer boundary. The cutoff involving the logarithmic weight controls the integral near the divisor.
- **Equations (4.3) and (4.17).** [Equation43](Equation43.lean) gives the boundary formula. [Equation417](Equation417.lean) uses the mass estimate to get zero. [LectureLimit](LectureLimit.lean) records the two limits in the ANNS formulation. Equality of the limits alone allows infinite mass.
- **Rank and regular levels.** [OpenLevels](OpenLevels.lean) passes from the estimates to the rank bound and to the tangential Levi form on high regular levels. In [OpenCriterion](OpenCriterion.lean), `VersionSeven.rank_and_levels` chooses an integer $\mu>b+1$. [ProofV7Puncture](ProofV7Puncture.lean) transports the hypotheses from the punctured open submanifold. The rank bound contradicts the hypothesis of Theorem 1.3(1). The regular level conclusion is recorded as `VersionSeven.corollary_4_3_v7`.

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
