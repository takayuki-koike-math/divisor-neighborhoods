# Lemma 3.1 and Theorem 1.2 with the ANNS Chapter V potential

These proofs use the smooth curve and potential definitions of [ANNS v0.72.0](https://github.com/takayuki-koike-math/anns-lean/tree/v0.72.0).
[Theorem 1.3(2)](../FiniteGrowth.lean) shares the coordinate changes and transverse equation lemmas.

## What is proved

In [Expression](Expression.lean), `Gamma.expression_at_of_normalized`
gives the local formula in lines 912–919 of the paper for the supplied function
and exponent. The two inputs on the **same** real function are

* `ANNS.ChapterV.NormalizedAt C ℓ Φ`, including the equation, a smooth
  positive factor, and its value one along the curve,
* `ANNS.ChapterV.Strong (U \ C) Φ` on the complement in an open neighborhood.

[SurfaceModel](SurfaceModel.lean) changes the model of the preferred charts
from `Fin 2 → ℂ` to `ℂ × ℂ` by a fixed complex linear equivalence.
[SmoothCurve](SmoothCurve.lean) obtains regularity of the embedded elliptic
curve from the section of the suspension retraction, using the local
equations of a holomorphic embedding. The generator in `NormalizedAt`
can thus be used as the second coordinate by the existing Ueda
prescribed-equation theorem. The smooth factor is unchanged.

[Levi](Levi.lean) applies the existing holomorphic disc calculation.
For the coordinate identification $e$, the ANNS value on $ev$ equals
$\pi$ times the paper's `thetaEntry` on $v$. Thus the sign in the
punctured neighborhood follows from `Strong`.

[Application](Application.lean) uses the finite subcover and tubular
normalization already proved for the paper. The main declarations are in
`DivisorNeighborhoods.Gamma`.

* `NormalizedPotential.finiteTypeData` supplies the level set and boundary
  data for Lemma 3.1.
* `lemma_3_1_of_normalized` proves that each $G_j$ is open and dense and
  contains all roots of unity, given the tube family, transport, elliptic
  retractions, the finite type criterion and the finite type inputs.
* `theorem_1_2_of_normalized` uses `theorem_1_2_of_orders`. It retains the
  suspension and tube family, the finite type criterion, the smooth normal
  tube, the normalized potential for finite type, and the Koike–Ogawa
  inputs on non-linearizability and plurisubharmonic functions.
  The local chart expression `UedaExpressions` is now a conclusion.

## Comparing the two definitions of Ueda type

The comparison is for the suspended elliptic curve with the retraction
used in Lemma 3.1. For every positive integer $n$,
[Order](Order.lean) proves

```lean
intrinsicOrder k C n ↔ HasOrder C n
```

* [Generator](Generator.lean) shows that a transverse equation generates
  the whole point ideal. [Transverse](Transverse.lean) recovers the
  nonzero differential of an ANNS defining equation using its product chart.
* [Germ](Germ.lean) identifies membership in $I_{C,x}^{n+1}$ with the
  germ of $c u_j-u_i=u_i^{n+1}g$ for a holomorphic $g$.
* On the curve, the normal differentials uniquely determine each scalar
  $c$. The germ identity then makes the scalars locally constant and
  gives the cocycle law. Pull them back by the suspension retraction
  after shrinking the patches. In the other direction compactness gives
  a finite subcover of the ANNS system.

[GammaOrdersV7](../GammaOrdersV7.lean) gives order one on **every** fiber
using the original equations and the unitary multiplier. Thus the
supremum cannot be zero. [Type](Type.lean) identifies both possible
values, including the indexing of the first obstruction.

```lean
FiniteType C m ↔ intrinsicType k C = (m : ℕ∞)
InfiniteType C ↔ intrinsicType k C = ⊤
```

The same comparison with a fixed first-order system uses the ANNS results
`System.attains_iff` and `System.infinite_iff` from `ANNSUeda.GaugeSystem`.

[SuspensionType](SuspensionType.lean) gives `lemma_3_1_of_anns` and
`theorem_1_2_of_anns`. The latter obtains the comparison on every fiber
before using the remaining hypotheses. It expresses class gamma by
`InfiniteType` and the absence of a flat neighborhood. In the finite
case the ANNS construction still has to supply `Strong` and
`NormalizedAt C m Φ` for the same function at the actual type $m$.
The other geometric and Koike–Ogawa inputs listed above remain.

## Tubular coordinates in Lemma 3.1

[SuspensionTube](SuspensionTube.lean) proves
`theorem_1_2_with_tube`. For the given suspension and family it proves
`∀ z, LocalLineTube (T.curve z)` **before** the finite type and potential
hypotheses. The previous theorem took this as an input on finite-type
fibers. In the separate `lemma_3_1_with_tube`, finite type $m$ already
supplies order one, since $m ≥ 1$.

The construction supplies the coordinates used in the passage from the
normal quadratic term to the connected level set in the paper, lines 920–922.

* [TubeBase](TubeBase.lean) uses the projection and section of the
  suspension to give the curve its charts. [NormalBundle](NormalBundle.lean)
  uses the unitary changes of the first-order system for the normal line.
* [TubePartition](TubePartition.lean) takes a finite subcover by the sets
  where the bump functions are one. [TubeAverage](TubeAverage.lean) averages
  transverse equations after changing to a common frame over the projection.
  The order-one identity gives $t_{jk}u_k-u_j=u_j^2 g$ locally. The averaged
  coordinate is therefore $u_j$ times a smooth factor equal to one on the
  curve. This preserves the transverse differential.
* [TubePair](TubePair.lean) and [TubeDerivative](TubeDerivative.lean)
  prove invertibility of the derivative of the projection paired with
  that coordinate. [TubeMap](TubeMap.lean) applies the smooth
  [local inverse](TubeLocal.lean). Compactness and injectivity on the
  curve give a [single inverse](TubeInverse.lean) near the zero section
  with [smooth local formulas](TubeShrink.lean).
* [UnitAtlas](UnitAtlas.lean) and [TubeRay](TubeRay.lean) give joint
  smoothness in signed radius and unit normal, including at radius zero.
  [TubeChart](TubeChart.lean) assembles the data of `LineTube`.

This step constructs the local chart on each surface. The family
`FamilyTube` and its embedding `TubeMap` into the threefold are still
inputs. The finite type criterion, the potential with both ANNS properties,
and the two remaining Koike–Ogawa inputs also remain external.

## Verification

Follow the [manifold build instructions](../README.md#reproduce-the-optional-build).
The same [preparation script](../prepare.py) and [source hashes](../sources.json)
cover this directory. In the prepared workspace, the following commands build
the proofs and display the types and axiom dependencies of the [62 audited declarations](Audit.lean).

```sh
lake build Bridges.Normalized.Audit
lake env lean Bridges/Normalized/Audit.lean
```
