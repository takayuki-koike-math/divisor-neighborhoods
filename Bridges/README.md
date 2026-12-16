# From the comparison cocycle to a finite-order obstruction

This optional build connects the [v7 core](../README.md) to ANNS, Oka and the Ueda linearization library. The default `lake build` at the repository root still needs only mathlib. The manuscript and the other projects are kept separate.

## What the proofs establish

Start with [Assembly.obstruction](Assembly.lean). For a fixed comparison bundle and a specified generator $\tau_0$ on the reduced center, it rules out an extension at order $m(2\mu+1)-1$ under the listed geometric hypotheses, with $\mu>b+1$ as in v7. Here $m$ bounds the local branch multiplicities. This gives an upper bound for the first failing order. It takes only one finite jet as the input to the contradiction. No compatibility across orders is assumed.

**The result is conditional.** In particular, follow the `geometry` hypothesis to `ChartEstimates`. It asks for a metric, a realization of the differential calculus in oriented charts, compatibility with volume, support conditions and pointwise estimates for the cutoff terms. From these hypotheses the proof derives the Stokes identities, the integral estimates and the contradiction at a point of Levi rank at least two for the modified potential. The local computations below supply pieces of that construction. They do not yet build `geometry` on an arbitrary complex manifold.

| v7 | Lean file | Scope |
| --- | --- | --- |
| Definition of type | [Flat](Flat.lean) | Extend the locally constant unitary cocycle to a finite ambient refinement, form the comparison transitions and transport the given identification to a generator of the zero jet. |
| Lemma 4.1 | [Jet](Jet.lean) | Use actual sections and stalks of the Ueda jet sheaf. Lift units on a finite cover and control their overlap error modulo the divisor ideal power. |
| (4.6) | [Germs](Germs.lean) and [Comparison](Comparison.lean) | Identify the reduced vanishing ideal with a radical by Oka's analytic Nullstellensatz. Use ANNS III.1.33 and III.1.38 and transport the ideal inclusions to the jet stalks. Local equations and a multiplicity bound are inputs. |
| Lemma 4.1 | [Weights](Weights.lean) | The lifted transitions have local logarithms divisible by $w^{2\mu+1}$. Prove the metric transformation law, divisibility of the antiholomorphic differential and equality of its coefficients on overlaps in a common chart. |
| (4.5), (4.11) | [Curvature](Curvature.lean) | Bound the real exterior derivative of the factored one-forms and the derivative of the logarithmic weight on compact chart pieces. The curvature bound also holds where $dw$ vanishes. |
| (4.5), (4.16) | [Metric](Metric.lean) | Apply ANNS compact Hermitian comparison to section norms, prove invariance of the exponent set and control the moving bands. |
| (2.4), §4, Corollary 4.3 | [Stokes](Stokes.lean) | Apply ANNS compact and boundary Stokes theorems given local coefficient and support data. For the boundary argument the bulk and boundary densities must be identified separately. |
| Lemma 3.1 | [Tube](Tube.lean) | Use the ANNS tubular neighborhood theorem. Given a trivialized normal form, obtain connected compact high levels and a neighborhood basis. The Levi sign is an additional input. |

Further work includes global gluing in the manifold calculus, identifying the Chern curvature and volume coefficients, the analytic steps of §2, the surface family of §3, and the cited results of Ueda and Koike–Ogawa.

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

The [core audit](../Audit.lean) inspects 23 declarations. The [additional audit](Audit.lean) displays six theorem types and inspects 32 more declarations. The expected axiom sets are subsets of `propext`, `Classical.choice` and `Quot.sound`. Always read the hypotheses in the types as well. Upstream linter warnings can appear when Lake replays dependencies.
