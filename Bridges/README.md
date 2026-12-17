# From the comparison cocycle to a finite-order obstruction

This optional build connects the [v7 core](../README.md) to ANNS, Oka and the Ueda linearization library. The default `lake build` at the repository root still needs only mathlib. The manuscript and the other projects are kept separate.

## What the proofs establish

[Gluing.lemma_4_1](MetricLemma.lean) constructs the metric from a single extension at order $m(2\mu+1)-1$, for $\mu\geq 1$. It gives a smooth positive rescaling of the ANNS reference metric. The curvature is smooth and closed in charts, vanishes on the center and transforms as a two-form. The estimates in (4.5) use one pair of constants on a fixed finite family of charts. The differential and curvature estimates apply to all vectors of background length at most one.

[Reduction.obstruction and Reduction.finite_type](Reduction.lean) follow the proof of Theorem 1.3(1). For a fixed generator $\tau_0$, the first theorem excludes an extension at the indicated order whenever $\mu>b+1$. The second theorem chooses $\mu$ and produces a positive failed order from the one-sided growth bound of v7. The order is an upper bound on the first failure. No compatibility of jets across different orders is required.

### How the assumptions changed

The earlier [Assembly.obstruction](Assembly.lean) takes a function from adapted frames to `ChartEstimates`. Its output includes a metric, a cutoff, a bound and estimates at every large level. The new [Reduction.chart_estimates](Reduction.lean) proves this step. It derives the exponential bounds from the actual derivatives of the logarithmic norm in manifold charts. The cutoff is fixed by the proof.

**The result is conditional.** These inputs expose the remaining geometric work.

- [Presentation](Gluing.lean) supplies the original local divisor equations, their ideal generators, the positive smooth reference coefficients, their transformation law and the norm identity for the canonical section. The unitary flat factor has absolute value one. Starting with an abstract effective divisor and constructing this presentation is open.
- [Length](UnitAxes.lean) encodes the background length in each coordinate chart. Continuity and positivity on the coordinate unit sphere, together with positive homogeneity, give the required local bound for all metric unit vectors.
- [LocalForms](Reduction.lean) supplies the realization of the form algebra, its volume and support properties, the cutoff rules and top-degree coefficient identities in two frames. The proof does not require continuously varying diagonalizing frames. Constructing these identities from a Kähler form, and building the Stokes inputs for the punctured domain, remain open.
- The modified potential still needs nonnegative Levi eigenvalues and continuous mass density. The positive-rank condition in `finite_type` is on its affine tail. Relating this spectral data to the original plurisubharmonic function, and realizing the punctured neighborhood and its measure, are separate tasks.

| v7 | Lean file | Scope |
| --- | --- | --- |
| Definition of type | [Flat](Flat.lean) | Extend the locally constant unitary cocycle to a finite ambient refinement, form the comparison transitions and transport the given identification to a generator of the zero jet. |
| Lemma 4.1 | [Jet](Jet.lean) | Use actual sections and stalks of the Ueda jet sheaf. Lift units on a finite cover and control their overlap error modulo the divisor ideal power. |
| (4.6) | [Germs](Germs.lean) and [Comparison](Comparison.lean) | Identify the reduced vanishing ideal with a radical by Oka's analytic Nullstellensatz. Use ANNS III.1.33 and III.1.38 and transport the ideal inclusions to the jet stalks. Local equations and a multiplicity bound are inputs. |
| Lemma 4.1 | [Weights](Weights.lean) | The lifted transitions have local logarithms divisible by $w^{2\mu+1}$. Prove the metric transformation law, divisibility of the antiholomorphic differential and equality of its coefficients on overlaps in a common chart. |
| Lemma 4.1 | [Patching](Patching.lean) and [Gluing](Gluing.lean) | Build the normalized cocycle and a smooth partition on a closed neighborhood. The logarithmic correction agrees with the local metric there and preserves the reference metric outside the supports. |
| Lemma 4.1 | [Coordinates](Coordinates.lean), [Connection](Connection.lean) and [Across](Across.lean) | Pull the holomorphic germs back to coordinates, form $\eta=-i\bar\partial F$, identify the normalized curvature with $dd^c\psi$ off the center and verify extension and coordinate changes. |
| (4.5), (4.11) | [Curvature](Curvature.lean) | Bound the real exterior derivative of the factored one-forms and the derivative of the logarithmic weight on compact chart pieces. The curvature bound also holds where $dw$ vanishes. |
| (4.5), (4.11) | [ManifoldMetric](ManifoldMetric.lean), [ReferenceBounds](ReferenceBounds.lean) and [MetricLemma](MetricLemma.lean) | Use finite subcovers and compact comparison to obtain uniform estimates from the glued metric. |
| (4.12)–(4.15) | [Coefficients](Coefficients.lean) and [UnitAxes](UnitAxes.lean) | Bound the cutoff derivatives, derive the wedge estimates from frame identities and control all three transferred integrands with a common constant. |
| (4.5), (4.16) | [Metric](Metric.lean) | Apply ANNS compact Hermitian comparison to section norms, prove invariance of the exponent set and control the moving bands. |
| (2.4), §4, Corollary 4.3 | [Stokes](Stokes.lean) | Apply ANNS compact and boundary Stokes theorems given local coefficient and support data. For the boundary argument the bulk and boundary densities must be identified separately. |
| Lemma 3.1 | [Tube](Tube.lean) | Use the ANNS tubular neighborhood theorem. Given a trivialized normal form, obtain connected compact high levels and a neighborhood basis. The Levi sign is an additional input. |

Other open work includes the analytic steps of §2, the surface family of §3, and the cited results of Ueda and Koike–Ogawa.

## Reproduce the optional build

Use Lean `v4.37.0-rc1`, Python 3.10 or newer, and Linux or WSL. Supply the following source directories. The development snapshot of Chapter III is required separately. This repository does not redistribute those sources.

| Flag | Input | Imported modules |
| --- | --- | ---: |
| `--anns` | [ANNS v0.52.0](https://github.com/takayuki-koike-math/anns-lean/tree/v0.52.0), containing `ANNS/ChapterI` | 183 |
| `--third` | ANNS Chapter III development snapshot of 2026-12-16, containing `ANNS/ChapterIII` | 20 |
| `--oka` | Oka 0.64.0, containing `Oka/Nullstellensatz.lean` | 49 |
| `--ueda` | [Ueda round 84](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/tree/0409621b26163ebdd4a39d6f710a0d99fa247510), containing `LeanProjects` | 177 + 31 from SiegelMajorant |

Run from the repository root. Replace the four example input paths and choose a new destination outside the input trees.

```sh
python3 Bridges/prepare.py \
  --anns /sources/anns-lean \
  --third /sources/anns-chapter-iii \
  --oka /sources/oka-lean \
  --ueda /sources/ueda-type-linearization-for-singular-curves \
  --dest "$HOME/v7-verification"
cd "$HOME/v7-verification"
lake exe cache get
lake build DivisorNeighborhoods Bridges.Audit
lake env lean Audit.lean
lake env lean Bridges/Audit.lean
```

[prepare.py](prepare.py) follows imports, checks the five groups of modules against [sources.json](sources.json) and stages copies in the new workspace. It never runs Lake in a source tree. Each group hash covers sorted module names and UTF-8 source, with NUL separators, universal newlines, the initial BOM removed and trailing whitespace stripped. A mismatched snapshot stops preparation before any destination is created.

The [core audit](../Audit.lean) inspects 23 declarations. The [additional audit](Audit.lean) displays nine theorem types and inspects 69 more declarations. The expected axiom sets are subsets of `propext`, `Classical.choice` and `Quot.sound`. Always read the hypotheses in the types as well. Upstream linter warnings can appear when Lake replays dependencies.
