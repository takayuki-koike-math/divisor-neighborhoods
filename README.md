# Divisor neighborhoods and Ueda theory

Takayuki Koike and Masakazu Takakura, *Pseudoconvexity and Pseudoconcavity of Divisor Neighborhoods and Ueda Theory*, [arXiv:2612.26812](https://arxiv.org/abs/2612.26812).

This repository contains supplementary Lean 4 code for the paper. The paper is the primary reference for the mathematical statements and proofs.

[日本語の案内](FORMALIZATION_INDEX_JA.md) · [Proofs by section](Bridges/README.md) · [Mathematical inputs](#mathematical-inputs) · [Reproducing the checks](#reproducing-the-checks)

## From the manuscript to the code

The paper asks what the boundary geometry of neighborhoods and the growth of plurisubharmonic functions tell us about a compact divisor. The table links to the manifold statements in this checkout. Follow the links in the last column to read the formal statements and their proofs.

| Manuscript | Statement | Lean proof |
| --- | --- | --- |
| Theorem 1.1 | A relatively compact locally pseudoconvex domain containing the support gives $q_\omega(D)\leq 0$. Equality characterizes unitary flatness on the domain and yields a neighborhood basis with smooth Levi-flat boundary. | [Degree and neighborhoods](Bridges/TraceGTProofV7.lean) · [surface case](Bridges/TraceGTSurfaceV7.lean) |
| Theorem 1.2 | One elliptic curve of class $(\gamma)$ has normal degree zero, a basis with connected strongly pseudoconcave boundaries and the upper bound for continuous functions plurisubharmonic off the curve. | [Suspension and tubes](Bridges/Normalized/SuspensionTube.lean) **Conditional on family and analytic inputs** |
| Theorem 1.3(1) | A smooth plurisubharmonic function blowing up along the divisor, with Levi rank at least two and the stated growth bound, forces a failure to lift the generator at some finite order. | [Finite type](Bridges/ProofV7Statement.lean) |
| Theorem 1.3(2) | For a smooth reduced curve on a surface, the Ueda type equals the infimum of the admissible growth exponents, with empty infimum $+\infty$. | [Growth exponents](Bridges/FiniteGrowth.lean) |
| Corollary 4.3 | In infinite type the Levi rank is at most one near the support. Sufficiently high regular levels are nonempty, compact, smooth and Levi-flat. | [Regular levels](Bridges/OpenCriterion.lean) |

## Mathematical inputs

**Theorem 1.1.** The proof starts from the geometric hypotheses of the paper. It identifies the [metric-independent degree](Bridges/TraceDegreeIdentificationV7.lean) with the pairing in (2.9) and proves the current identity for the logarithm of the canonical section in the flat case. The [direct Poincaré–Lelong formula](Bridges/README.md#integration-over-singular-components-in-28) from ANNS III.2.99 handles singular components without a resolution hypothesis. The [boundary regularity argument](Bridges/README.md#boundary-regularity-in-lemma-23) proves the case of Gilbarg–Trudinger 8.13 used in Lemma 2.3. On surfaces the [intersection calculation](Bridges/TraceSurfaceProofV7.lean) identifies the degree with the integer $D\cdot D$.

**Theorem 1.2.** The [suspension argument](Bridges/README.md#theorem-12) gives systems of every order at nontorsion parameters. The [proof of Lemma 3.1](Bridges/Normalized/README.md) recovers the local expression of a normalized potential, compares the two definitions of type and constructs the smooth normal tube on each fiber. The statement still takes the suspension and its family of tubes, holonomy, finite-type criterion and potential, nonlinearizability implication and pointwise finiteness on the curve as inputs.

**Theorem 1.3(1) and Corollary 4.3.** These proofs use the flat extension and initial generator fixed in the paper. The support may be singular or reducible and the divisor may have multiplicities. Starting with the flat structure on the support alone, the [construction](Bridges/FlatExtensionV7.lean) takes a continuous neighborhood retraction as input. The corollary assumes infinite type for the chosen comparison and generator.

**Theorem 1.3(2).** The [order comparison](Bridges/CurveIntrinsicV7.lean) identifies the first failed lift. The [final proof](Bridges/FiniteGrowth.lean) identifies this order with the ANNS type and applies ANNS V.4.6 to prove [existence](Bridges/FiniteUpper.lean) for every exponent above the finite type and [constancy](Bridges/FiniteLower.lean) for slower growth. Part (1) handles infinite type. Neither analytic result is an argument of the final theorem. See the [three formulations](Bridges/README.md#theorem-132).

**Integration status.** [PR #23](https://github.com/takayuki-koike-math/divisor-neighborhoods/pull/23) constructs the flat extension directly from compactness. The remaining series [#27](https://github.com/takayuki-koike-math/divisor-neighborhoods/pull/27) through [#31](https://github.com/takayuki-koike-math/divisor-neighborhoods/pull/31) proves all three assertions of Theorem 1.2 for [one example](https://github.com/takayuki-koike-math/divisor-neighborhoods/blob/140051db70332b90cdef101ce01ac6f9d575a23f/Bridges/Normalized/CycleExample.lean). The checks below cover the integrated proofs through the fiberwise tube construction.

## Reproducing the checks

The [root project](lakefile.toml) builds the [mathlib-only core](CORE.md). The **manifold theorems in the table** use a separate build with [ANNS v0.73.0](https://github.com/takayuki-koike-math/anns-lean/tree/v0.73.0), including its Oka and Ueda libraries. The project pins Lean `v4.37.0-rc1` and [mathlib](lake-manifest.json) at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Use Linux or WSL, Git, Elan and Python 3.10 or later. From the repository root, point the command at the ANNS checkout. Use an unused destination outside the two source trees. [Preparation](Bridges/prepare.py) verifies the imported sources against [their hashes](Bridges/sources.json) before staging a copy. See the [dependency table and build instructions](Bridges/README.md#reproduce-the-optional-build).

```sh
python3 Bridges/prepare.py \
  --anns /sources/anns-lean \
  --dest "$HOME/divisor-verification"
cd "$HOME/divisor-verification"
lake exe cache get
lake build DivisorNeighborhoods Bridges.Audit Bridges.Normalized.Audit
lake env lean Audit.lean
lake env lean Bridges/Audit.lean
lake env lean Bridges/Normalized/Audit.lean
```

The [core audit](Audit.lean), [manifold audit](Bridges/Audit.lean) and [Lemma 3.1 audit](Bridges/Normalized/Audit.lean) inspect theorem types and axiom dependencies. The expected axioms are subsets of `propext`, `Classical.choice` and `Quot.sound`. An assumption passed as a theorem argument appears in the type. It can be present even when the axiom check passes.

## About the formalization

OpenAI Codex generated Lean code and documentation from the manuscript with guidance from Takayuki Koike. Lean checks the formal statements. Their correspondence with the paper remains a matter for mathematical review.

## Funding

The paper acknowledges JSPS Grant-in-Aid for Scientific Research (C) 23K03119 for Takayuki Koike and JST SPRING, Japan, Grant Number JPMJSP2156 for Masakazu Takakura.

## License

The original Lean and Python source files in this repository are licensed under the [Apache License, Version 2.0](LICENSE). External dependencies retain their respective licenses.
