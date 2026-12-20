# Divisor neighborhoods and Ueda theory

Supplementary Lean 4 code for Takayuki Koike and Masakazu Takakura’s *Pseudoconvexity and Pseudoconcavity of Divisor Neighborhoods and Ueda Theory*. The formalization follows **version 7** of the manuscript. The paper is the primary reference for the mathematical statements and proofs.

[日本語の案内](FORMALIZATION_INDEX_JA.md) · [Proofs by section](Bridges/README.md) · [Mathematical inputs](#mathematical-inputs) · [Reproducing the checks](#reproducing-the-checks)

## From the manuscript to the code

The paper asks what the boundary geometry of neighborhoods and the growth of plurisubharmonic functions tell us about a compact divisor. The table links to the manifold statements on `main`. All declaration names are relative to `DivisorNeighborhoods`.

| Manuscript | Statement | Lean declaration |
| --- | --- | --- |
| Theorem 1.1 | A relatively compact locally pseudoconvex domain containing the support gives $q_\omega(D)\leq 0$. Equality characterizes unitary flatness on the domain and yields a neighborhood basis with smooth Levi-flat boundary. | [`Trace.theorem_1_1_v7_complete`](Bridges/TraceGTProofV7.lean) · [surface case](Bridges/TraceGTSurfaceV7.lean) |
| Theorem 1.2 | One elliptic curve of class $(\gamma)$ has normal degree zero, a basis with connected strongly pseudoconcave boundaries and the upper bound for continuous functions plurisubharmonic off the curve. | [`Gamma.theorem_1_2_of_orders`](Bridges/GammaOrdersV7.lean) **Conditional on family and analytic inputs** |
| Theorem 1.3(1) | A smooth plurisubharmonic function blowing up along the divisor, with Levi rank at least two and the stated growth bound, forces a failure to lift the generator at some finite order. | [`VersionSeven.theorem_1_3_1_v7`](Bridges/ProofV7Statement.lean) |
| Theorem 1.3(2) | For a smooth reduced curve on a surface, the Ueda type equals the infimum of the admissible growth exponents, with empty infimum $+\infty$. | [`VersionSeven.theorem_1_3_2_on_curve_v7`](Bridges/CurveIntrinsicV7.lean) **Uses two finite-type results** |
| Corollary 4.3 | In infinite type the Levi rank is at most one near the support. Sufficiently high regular levels are nonempty, compact, smooth and Levi-flat. | [`VersionSeven.corollary_4_3_v7`](Bridges/OpenCriterion.lean) |

## Mathematical inputs

**Theorem 1.1.** The proof starts from the geometric hypotheses of v7. It identifies the [metric-independent degree](Bridges/TraceDegreeIdentificationV7.lean) with the pairing in (2.9) and proves the current identity for the logarithm of the canonical section in the flat case. The [direct Poincaré–Lelong formula](Bridges/README.md#integration-over-singular-components-in-28) from ANNS III.2.99 handles singular components without a resolution hypothesis. The [boundary regularity argument](Bridges/README.md#boundary-regularity-in-lemma-23) proves the case of Gilbarg–Trudinger 8.13 used in Lemma 2.3. On surfaces the [intersection calculation](Bridges/TraceSurfaceProofV7.lean) identifies the degree with the integer $D\cdot D$.

**Theorem 1.2.** The [proof on the suspension family](Bridges/README.md#theorem-12) constructs transverse systems of every order at nontorsion parameters and uses Lemma 3.1 and Baire’s theorem. The statement on `main` still requires the topological gluing, tubes, prescribed holonomy, finite-type classification and potentials, the nonlinearizability implication and pointwise finiteness on the curve.

**Theorem 1.3(1) and Corollary 4.3.** These proofs use the flat extension and initial generator fixed in v7. The support may be singular or reducible and the divisor may have multiplicities. Starting with the flat structure on the support alone, the [construction on `main`](Bridges/FlatExtensionV7.lean) takes a continuous neighborhood retraction as input. The corollary assumes infinite type for the chosen comparison and generator.

**Theorem 1.3(2).** The [order comparison](Bridges/CurveIntrinsicV7.lean) relates transverse equations to the first failed lift. The proof handles infinite type using part (1). At positive finite type $\ell$, [`UedaGrowthAtType`](Bridges/CurveGrowthV7.lean) supplies existence of a strictly plurisubharmonic potential for each exponent above $\ell$ and constancy for sufficiently slow plurisubharmonic growth below $\ell$.

**Work awaiting ANNS integration.** [PR #23](https://github.com/takayuki-koike-math/divisor-neighborhoods/pull/23) constructs the flat extension directly from compactness. The series [#24](https://github.com/takayuki-koike-math/divisor-neighborhoods/pull/24) through [#31](https://github.com/takayuki-koike-math/divisor-neighborhoods/pull/31) proves all three assertions of Theorem 1.2 for [one example](https://github.com/takayuki-koike-math/divisor-neighborhoods/blob/140051db70332b90cdef101ce01ac6f9d575a23f/Bridges/Normalized/CycleExample.lean). These proofs use development versions of the dependencies and are outside the build below.

## Reproducing the checks

The [root project](lakefile.toml) builds the [mathlib-only core](CORE.md). The **manifold theorems in the table** use a separate build with [ANNS v0.69.0](https://github.com/takayuki-koike-math/anns-lean/tree/9147a582240eb48faed7cfb335d9bfc80b8b978f), including Oka, and [Ueda-type linearization for singular curves](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/tree/93f9337745c16a3e8a3b735a3163d0e5160443fc). The project pins Lean `v4.37.0-rc1` and [mathlib](lake-manifest.json) at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Use Linux or WSL, Git, Elan and Python 3.10 or later. From the repository root, point the following command at the two checkouts linked above. Use an unused destination outside all three trees. [Preparation](Bridges/prepare.py) verifies the imported sources against [their hashes](Bridges/sources.json) before staging a copy. See the [dependency table and build instructions](Bridges/README.md#reproduce-the-optional-build).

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

To inspect the statements in the prepared workspace, save this as `Inspect.lean` and run `lake env lean Inspect.lean`.

```lean
import Bridges.TraceGTProofV7
import Bridges.GammaOrdersV7
import Bridges.ProofV7Statement
import Bridges.CurveIntrinsicV7
import Bridges.OpenCriterion

open DivisorNeighborhoods

#check Trace.theorem_1_1_v7_complete
#check Gamma.theorem_1_2_of_orders
#check VersionSeven.theorem_1_3_1_v7
#check VersionSeven.theorem_1_3_2_on_curve_v7
#check VersionSeven.corollary_4_3_v7
```

The [core audit](Audit.lean) and [manifold audit](Bridges/Audit.lean) inspect theorem types and axiom dependencies. The expected axioms are subsets of `propext`, `Classical.choice` and `Quot.sound`. An assumption passed as a theorem argument appears in the type. It can be present even when the axiom check passes.

## Manuscript and verification

OpenAI Codex generated Lean code and documentation from the manuscript with guidance from Takayuki Koike. Lean checks the formal statements. Their correspondence with the paper remains a matter for mathematical review.

The following SHA-256 digests identify the copies used for this formalization.

| Version 7 | SHA-256 |
| --- | --- |
| Manuscript PDF | `d3f36f03b854e62f1848f4b7eb7361e2a433477d67130c167fef18fa7cbea99e` |
| TeX source | `6257feb9b25a064cedfb42a527e6c77a125d166d20b0f04e2d65920fcc79a1fa` |

## Funding

The paper acknowledges JSPS Grant-in-Aid for Scientific Research (C) 23K03119 for Takayuki Koike and JST SPRING, Japan, Grant Number JPMJSP2156 for Masakazu Takakura.

## License

The original Lean and Python source files in this repository are licensed under the [Apache License, Version 2.0](LICENSE). External dependencies retain their respective licenses.
