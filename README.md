# Pseudoconvexity and Pseudoconcavity of Divisor Neighborhoods and Ueda Theory

This repository contains supplementary Lean 4 code for Takayuki Koike and Masakazu Takakura’s preprint *Pseudoconvexity and Pseudoconcavity of Divisor Neighborhoods and Ueda Theory* ([arXiv:2612.26812](https://arxiv.org/abs/2612.26812)). The paper is the primary reference for the mathematical statements and proofs.

The Lean formalization follows the main proof strategy of the paper. Takayuki Koike discussed the argument and the background results it uses with ChatGPT and Codex. OpenAI Codex generated the Lean code from the completed manuscript and Koike’s guidance. ChatGPT helped prepare the documentation. When this supplement was prepared, Koike could not yet read Lean code independently and relied on reports from ChatGPT and Codex about their checks of the formal statements and proofs.

## From the manuscript to the code

**Theorem 1.1** concerns a nonzero effective divisor $D$ with compact connected reduced support $Y$ in a connected Kähler manifold $(X,\omega)$ of dimension $n\geq 2$. Suppose that $Y$ lies in a relatively compact locally pseudoconvex domain $\Omega$ with $X\setminus\overline{\Omega}\neq\emptyset$. Then $q_\omega(D)\leq 0$, with equality exactly when $[D]$ is unitary flat on $\Omega$. In the equality case, $Y$ has a basis of neighborhoods with smooth Levi-flat boundary.

The Lean statements of Theorems 1.1–1.3 and Corollary 4.3 take the geometric data of the paper as inputs. **They require no additional background theorem as an argument.** For example, the proof of Theorem 1.1 establishes the boundary regularity used in Lemma 2.3, and the proof of Theorem 1.3 (2) uses Ueda’s growth theorems from ANNS.

[All six lemmas](#lemmas) · [Proofs and hypotheses](Bridges/README.md) · [Reproducing the checks](#reproducing-the-checks) · [日本語の案内](FORMALIZATION_INDEX_JA.md)

| Paper | Conclusion or construction | Lean declaration |
| --- | --- | --- |
| Theorem 1.1 | Nonpositivity of $q_\omega(D)$, the unitary flatness criterion and the Levi-flat neighborhood basis. | [`DegreeAndNeighborhoods`](Bridges/TraceGTProofV7.lean#L34) · [proof](Bridges/TraceGTProofV7.lean#L106) |
| Theorem 1.2 | A single elliptic curve of class $(\gamma)$ with normal degree zero, strongly pseudoconcave neighborhoods and the upper bound in (3). | [`theorem_1_2_anns`](Bridges/Normalized/Theorem12.lean#L28) |
| Theorem 1.3 (1) | Under the growth and Levi rank hypotheses, the initial generator fails to extend at some finite order. | [`theorem_1_3_1_of_compact`](Bridges/Compact/FlatCompact.lean#L74) |
| Theorem 1.3 (2) | For a smooth reduced curve on a surface, the Ueda type equals the infimum of the admissible growth exponents. | [`theorem_1_3_2`](Bridges/FiniteGrowth.lean#L105) |
| Corollary 4.3 | For a comparison line of infinite type and a function satisfying the growth hypotheses, the Levi rank is at most one near $Y$ and sufficiently high regular levels are compact and Levi-flat. | [`corollary_4_3_of_compact`](Bridges/Compact/FlatCompact.lean#L101) |

For **Theorem 1.2 (3)**, let $V$ be any open neighborhood of the curve $C$. Every continuous $\Phi:V\to(-\infty,+\infty]$ that is plurisubharmonic on $V\setminus C$ is bounded above on a smaller neighborhood of $C$. The paper invokes Koike–Ogawa, Theorem 1.5. The [Lean proof](Bridges/Normalized/README.md#all-three-assertions-of-theorem-12) chooses a parameter with small cycles in the same Baire intersection and proves the bound directly for that example. The [alternative argument](Bridges/Normalized/KOExample.lean) assumes a dynamical result of Pérez-Marco.

## Lemmas

| Paper | Conclusion or construction | Lean declaration |
| --- | --- | --- |
| Lemma 2.1 | Existence and uniqueness for the weak Dirichlet problem, with interior smoothness for smooth data. | [`lemma_2_1_of_kahler_form`](Bridges/TraceDirichletLemmaV7.lean#L35) |
| Lemma 2.2 | The complex Hessian belongs to $L^2$ and its square has nonnegative integral against $B_\omega$. | [`lemma_2_2_of_kahler_form`](Bridges/Dirichlet/Lemmas.lean#L101) |
| Lemma 2.3 | The local weighted $L^2$ estimate and the integral inequality with its error term on $\Omega\cap V$. | [`lemma_2_3_of_kahler_form`](Bridges/Dirichlet/Lemmas.lean#L42) |
| Lemma 3.1 | Each parameter set $G_j$ is open and dense in the unit circle and contains every root of unity. | [`lemma_3_1_and_density`](Bridges/Normalized/GammaExample.lean#L27) |
| Lemma 4.1 | Infinite type gives a smooth Hermitian metric satisfying the estimates in (4.5) for each integer $\mu\geq 1$. | [`lemma_4_1_ANNS`](Bridges/LectureMass.lean#L71) · [metric construction](Bridges/OpenCriterion.lean#L53) |
| Lemma 4.2 | The metric estimates for $\mu>b+1$ imply $\int_{U\setminus Y}(dd^c u)^2\wedge\omega^{n-2}=0$. | [`lemma_4_2`](Bridges/Lemma42.lean#L78) |

After building the manifold proofs, you can inspect the hypotheses and axiom dependencies of a statement in Lean. For example, [the Dirichlet audit](Bridges/Dirichlet/Audit.lean) uses these commands for Lemma 2.3. The `#print Tensor.LocalResult` line expands the weighted conclusion.

```lean
import Bridges.Dirichlet.Lemmas

open DivisorNeighborhoods.Trace

#check lemma_2_3_of_kahler_form
#print Tensor.LocalResult
#print axioms lemma_2_3_of_kahler_form
```

## How the proof is organized

1. **Theorem 1.1.** The [Dirichlet estimates](Bridges/Dirichlet/Lemmas.lean) apply to any smooth $f\in W^{1,2}_0(\Omega,\mathbb R)$ with $\Delta_\omega f\in L^2$. The [boundary regularity argument](Bridges/README.md#boundary-regularity-in-lemma-23) proves the case of Gilbarg–Trudinger 8.13 needed here. The [direct Poincaré–Lelong formula](Bridges/README.md#integration-over-singular-components-in-28) from ANNS III.2.99 handles singular components. The proof identifies the [metric-independent degree](Bridges/TraceDegreeIdentificationV7.lean) with the pairing in (2.9). In the equality case, the logarithm of the squared norm of the canonical section in a flat metric is plurisubharmonic and satisfies $dd^c\log\lVert s_D\rVert_h^2=T_D$. On a [surface](Bridges/TraceGTSurfaceV7.lean#L31), $q_\omega(D)$ is the [self-intersection number](Bridges/TraceSurfaceProofV7.lean) $D\cdot D$.
2. **Theorem 1.2.** A [family of suspensions](Bridges/Normalized/README.md) yields a smooth elliptic curve $C$ in a connected noncompact complex surface. The proof shows that [the normal line has degree zero](Bridges/Normalized/NormalDegree.lean) and identifies [class $(\gamma)$](Bridges/Normalized/GammaClass.lean) with infinite type and the absence of a flat neighborhood. The curve has a basis of relatively compact neighborhoods with smooth, connected, strongly pseudoconcave boundaries.
3. **Theorem 1.3 (1) and Corollary 4.3.** The support $Y$ has a Kähler neighborhood and $[D]|_Y$ is unitary flat. The [construction from the compact support](Bridges/Compact/FlatCompact.lean) uses ANNS IV.6.4–5 to obtain a flat extension and an initial generator, even for singular or reducible support. No retraction is required as input. For the fixed comparison and generator of the paper, see [Theorem 1.3 (1)](Bridges/ProofV7Statement.lean#L52) and [Corollary 4.3](Bridges/OpenCriterion.lean#L134). The function $\Phi$ is smooth and plurisubharmonic off $Y$, tends to $+\infty$ along $Y$ and satisfies $\Phi=O(r_D^{-b})$ for some $b>0$. If its Levi rank is at least two, the comparison line has finite type.
4. **Theorem 1.3 (2).** The [order comparison](Bridges/CurveIntrinsicV7.lean) identifies the Ueda type with the first failed lift. Here the admissible exponents $b>0$ refer to strictly plurisubharmonic functions with the blow-up and growth conditions above. For finite type, ANNS V.4.6 gives [existence](Bridges/FiniteUpper.lean) for every larger growth exponent and [constancy](Bridges/FiniteLower.lean) for slower growth. Part (1) handles infinite type, where the infimum of the empty set is $+\infty$. See the [three formulations](Bridges/README.md#theorem-132).

### Consequences for neighborhoods

[Consequences of Theorem 1.1](Bridges/AfterTheorem11.lean) include $q_\omega(D)=0$ when the real first Chern class of $[D]|_Y$ vanishes in singular cohomology, the neighborhood conclusion when $[D]|_Y$ is unitary flat, and the characterization of class $(\beta)$ for a smooth compact curve with topologically trivial normal bundle on a Kähler surface.

The bound in Theorem 1.2 (3) [rules out](Bridges/Normalized/NoDivergentPSH.lean) a continuous plurisubharmonic function on a punctured neighborhood of $C$ tending to $+\infty$ along $C$. The [same curve](Bridges/Normalized/AfterTheorem12.lean) has a Kähler neighborhood $W$ in which no relatively compact neighborhood of $C$ is locally pseudoconvex.

## Reproducing the checks

The [root project](lakefile.toml) builds the [mathlib-only core](CORE.md). The **manifold statements in both tables** use a separate build with [ANNS v0.89.0](https://github.com/takayuki-koike-math/anns-lean/tree/v0.89.0) ([commit 113fc6c](https://github.com/takayuki-koike-math/anns-lean/commit/113fc6c5c06e11cce6272a2432dfe3c3284423e9)), including its Oka and Ueda libraries. The project pins Lean `v4.37.0-rc1` and [mathlib](lake-manifest.json) at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

**Dependency order.** ANNS V.4.6 supplies the estimates used in [Theorem 1.3 (2)](Bridges/FiniteGrowth.lean#L91-L155). The [finite growth example](https://github.com/takayuki-koike-math/anns-lean/blob/v0.89.0/docs/papers/divisor/FiniteGrowthExample.lean) in the ANNS documentation then applies Theorem 1.3 (2). Neither the ANNS library nor this supplement imports that example.

Use Linux or WSL with Git, Python 3.10 or later and [Elan](https://github.com/leanprover/elan). Run the following in a fresh shell from this repository’s root. [Preparation](Bridges/prepare.py) checks the [source hashes](Bridges/sources.json) and [import graph](Bridges/README.md#reproduce-the-optional-build) before copying the required files to a separate workspace.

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

The [core audit](Audit.lean), [manifold audit](Bridges/Audit.lean), [audit of Lemmas 2.3 and 2.2](Bridges/Dirichlet/Audit.lean), [flat extension audit](Bridges/Compact/Audit.lean) and [eight audits for Theorem 1.2](Bridges/Normalized/README.md#verification) report theorem types and axiom dependencies. The expected axioms are subsets of `propext`, `Classical.choice` and `Quot.sound`. A hypothesis passed as a theorem argument appears in the type even when the axiom check passes.

**Checks with ANNS v0.89.0.** Using the compiled dependencies, we rebuilt all 592 proof modules and ran the 12 audit files with Lean. All 2,474 axiom reports used only the three axioms listed above or none. The types of the public declarations matched those in the previous build. We also compiled the [growth threshold example](https://github.com/takayuki-koike-math/anns-lean/blob/v0.89.0/docs/papers/divisor/FiniteGrowthExample.lean) separately against these proofs.

Lean checks the formal proofs. Comparing the formal statements with the paper requires mathematical judgment.

## Funding

The manuscript acknowledges support for Takayuki Koike from JSPS KAKENHI Grant Number JP23K03119 and for Masakazu Takakura from JST SPRING, Japan Grant Number JPMJSP2156.

The Lean formalization also acknowledges support from MEXT Supporting Pioneering Research through AI for 1,000 Discovery challenges Program (SPReAD) Japan Grant Number JPMXP1726263378.

## License

The original Lean and Python source files in this repository are licensed under the [Apache License, Version 2.0](LICENSE). External dependencies retain their respective licenses.
