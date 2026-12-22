# Divisor neighborhoods and Ueda theory

Takayuki Koike and Masakazu Takakura, *Pseudoconvexity and Pseudoconcavity of Divisor Neighborhoods and Ueda Theory*, [arXiv:2612.26812](https://arxiv.org/abs/2612.26812).

This repository contains supplementary Lean 4 code for the paper. The paper is the primary reference for the mathematical statements and proofs.

[日本語の案内](FORMALIZATION_INDEX_JA.md) · [Proofs by section](Bridges/README.md) · [Mathematical inputs](#mathematical-inputs) · [Reproducing the checks](#reproducing-the-checks)

## From the paper to the code

The paper asks what the boundary geometry of neighborhoods and the growth of plurisubharmonic functions tell us about a compact divisor. In Theorems 1.1 and 1.3, $D$ is a nonzero effective divisor with compact connected reduced support $Y$ on a connected complex manifold of dimension $n\geq 2$. The links lead to the manifold statements and their proofs.

| Paper | Statement | Lean proof |
| --- | --- | --- |
| Theorem 1.1 | For a Kähler manifold $X$, a relatively compact locally pseudoconvex domain $\Omega$ containing $Y$ with $X\setminus\overline{\Omega}\neq\emptyset$ gives $q_\omega(D)\leq 0$. Equality characterizes unitary flatness on the domain and yields a basis of neighborhoods with smooth Levi-flat boundary. | [Degree and neighborhoods](Bridges/TraceGTProofV7.lean) · [surface case](Bridges/TraceGTSurfaceV7.lean) |
| Theorem 1.2 | One smooth elliptic curve of class $(\gamma)$ on a connected noncompact complex surface has normal degree zero, a basis of neighborhoods with smooth connected strongly pseudoconcave boundaries and the upper bound in (3). | [All three assertions](Bridges/Normalized/Theorem12.lean) · [Lemma 3.1](Bridges/Normalized/GammaExample.lean) |
| Theorem 1.3(1) | A smooth plurisubharmonic function blowing up along the divisor, with Levi rank at least two and the stated growth bound, forces a failure to lift the generator at some finite order. | [Finite type](Bridges/ProofV7Statement.lean) |
| Theorem 1.3(2) | For a smooth reduced curve on a surface, the Ueda type equals the infimum of the admissible growth exponents, with empty infimum $+\infty$. | [Growth exponents](Bridges/FiniteGrowth.lean) |
| Corollary 4.3 | If the comparison has infinite type, a smooth plurisubharmonic function with the stated blow-up and growth conditions has Levi rank at most one near $Y$. Sufficiently high regular levels are nonempty, compact, smooth and Levi-flat. | [Regular levels](Bridges/OpenCriterion.lean) |

## Mathematical inputs

**Theorem 1.1.** The proof starts from the geometric hypotheses of the paper. It identifies the [metric-independent degree](Bridges/TraceDegreeIdentificationV7.lean) with the pairing in (2.9) and proves the current identity for the logarithm of the canonical section in the flat case. The [direct Poincaré–Lelong formula](Bridges/README.md#integration-over-singular-components-in-28) from ANNS III.2.99 handles singular components without a resolution hypothesis. The [boundary regularity argument](Bridges/README.md#boundary-regularity-in-lemma-23) proves the case of Gilbarg–Trudinger 8.13 used in Lemma 2.3. On surfaces the [intersection calculation](Bridges/TraceSurfaceProofV7.lean) identifies the degree with the integer $D\cdot D$.

[Lemmas 2.3 and 2.2](Bridges/Dirichlet/Lemmas.lean) can also be used independently for any smooth $f\in W^{1,2}_0(\Omega,\mathbb R)$ with $\Delta_\omega f\in L^2$. The local result takes a nonnegative smooth test of compact support in $V$. The global result gives $dd^c f\in L^2$ and $\int_\Omega (dd^c f)^2\wedge B_\omega\geq 0$.

[Consequences of Theorem 1.1](Bridges/AfterTheorem11.lean) include $q_\omega(D)=0$ when the real first Chern class of $[D]|_Y$ vanishes in singular cohomology, the neighborhood conclusion when $[D]|_Y$ is unitary flat, and the characterization of class $(\beta)$ for a smooth compact curve with topologically trivial normal bundle on a Kähler surface.

**Theorem 1.2.** The [existence theorem](Bridges/Normalized/Theorem12.lean) constructs a single pair satisfying (1)–(3). The [proof of Lemma 3.1](Bridges/Normalized/README.md) constructs the suspension family and its tubes and uses ANNS IV.7 and V.4.6. In (1) the [normal line](Bridges/Normalized/NormalDegree.lean) is glued by the transverse derivatives on the selected elliptic curve. Its degree is zero in the ANNS Picard group. The [class comparison](Bridges/Normalized/GammaClass.lean) identifies ANNS class $(\gamma)$ with infinite type and the absence of a flat neighborhood.

In (3), take a continuous function with values in $(-\infty,+\infty]$ on any open neighborhood of the curve. If it is plurisubharmonic off the curve, it has a uniform real upper bound on a smaller neighborhood of the entire curve. Where the paper invokes Koike–Ogawa, Theorem 1.5, the [Lean proof](Bridges/Normalized/README.md#all-three-assertions-of-theorem-12) chooses a parameter with small cycles inside the same Baire intersection and proves the bound directly. The [alternative argument](Bridges/Normalized/KOExample.lean) assumes a dynamical result of Pérez-Marco.

The [two neighborhood conclusions following Theorem 1.2](Bridges/Normalized/AfterTheorem12.lean) hold for the same curve. It has a Kähler neighborhood $W$ in which no open neighborhood of the curve with compact closure in $W$ is locally pseudoconvex.

[A further consequence of (3)](Bridges/Normalized/NoDivergentPSH.lean) holds on every open neighborhood $V$ of the same curve. No continuous plurisubharmonic function $\Phi:V\setminus C\to\mathbb R$ tends to $+\infty$ along $C$. Extending such a function by $+\infty$ on $C$ would contradict the bound in (3).

**Theorem 1.3(1) and Corollary 4.3.** The hypotheses include a Kähler neighborhood of $Y$ and unitary flatness of $[D]|_Y$. The proofs use the flat extension and initial generator fixed in the paper. The support may be singular or reducible and the divisor may have multiplicities. The [construction from the compact support](Bridges/Compact/FlatCompact.lean) obtains the extension and generator from the given flat structure using ANNS IV.6.4–5. No neighborhood retraction is required as input. The corollary assumes infinite type for the chosen comparison and generator.

**Theorem 1.3(2).** The [order comparison](Bridges/CurveIntrinsicV7.lean) identifies the first failed lift. The [final proof](Bridges/FiniteGrowth.lean) identifies this order with the ANNS type and applies ANNS V.4.6 to prove [existence](Bridges/FiniteUpper.lean) for every exponent above the finite type and [constancy](Bridges/FiniteLower.lean) for slower growth. Part (1) handles infinite type. Neither analytic result is an argument of the final theorem. See the [three formulations](Bridges/README.md#theorem-132).

## Reproducing the checks

The [root project](lakefile.toml) builds the [mathlib-only core](CORE.md). The **manifold theorems in the table** use a separate build with [ANNS v0.75.0](https://github.com/takayuki-koike-math/anns-lean/tree/v0.75.0), including its Oka and Ueda libraries. The project pins Lean `v4.37.0-rc1` and [mathlib](lake-manifest.json) at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Use Linux or WSL, Git, Elan and Python 3.10 or later. From the repository root, replace `/sources/anns-lean` with the path to the ANNS checkout. Choose a new destination outside both source trees. [Preparation](Bridges/prepare.py) verifies the imported sources against [their hashes](Bridges/sources.json) before staging a copy. See the [dependency table and build instructions](Bridges/README.md#reproduce-the-optional-build).

```sh
python3 Bridges/prepare.py \
  --anns /sources/anns-lean \
  --dest "$HOME/divisor-verification"
cd "$HOME/divisor-verification"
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

## About the formalization

OpenAI Codex generated Lean code and documentation from the manuscript with guidance from Takayuki Koike. Lean checks the formal statements. Their correspondence with the paper remains a matter for mathematical review.

## Funding

The manuscript acknowledges support for Takayuki Koike from JSPS KAKENHI Grant Number JP23K03119 and for Masakazu Takakura from JST SPRING, Japan Grant Number JPMJSP2156.

The Lean formalization was also supported by MEXT Supporting Pioneering Research through AI for 1,000 Discovery challenges Program (SPReAD) Japan Grant Number JPMXP1726263378.

## License

The original Lean and Python source files in this repository are licensed under the [Apache License, Version 2.0](LICENSE). External dependencies retain their respective licenses.
