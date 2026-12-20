# Lemma 3.1 and Theorem 1.2 with the ANNS Chapter V potential

This optional part uses the ANNS development snapshot `two-1`. The paper's
ordinary build and [base verification](../README.md) are unchanged.
The extension results of Section 4 are independent of this directory.

## What is proved

In [Expression](Expression.lean), `Gamma.expression_at_of_normalized`
gives the local formula in lines 912–919 of v7 for the supplied function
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
normalization already proved for v7. The main declarations are in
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
normal quadratic term to the connected level set in v7, lines 920–922.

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

## Reproducing the optional verification

Use the [base checkouts](../README.md) of ANNS v0.64.0 and Ueda at
`93f9337745c16a3e8a3b735a3163d0e5160443fc`. For `--growth`, supply the
unpacked ANNS snapshot `anns-ueda-two-1.zip` containing
`ANNSUeda/ChapterV/SurfaceGrowth.lean` (archive SHA-256
`f211849545a7a27aca0303352be9ddb02940a8332d5b6c92ad14bb87d8630500`).
This development input is maintained separately by ANNS and is not part
of v0.64.0. Run from the repository root with Python 3.10+ and an unused
destination outside all inputs.

```sh
python3 -B Bridges/Normalized/stage.py \
  --anns /sources/anns-lean \
  --ueda /sources/ueda-type-linearization-for-singular-curves \
  --growth /sources/two-1 \
  --dest "$HOME/v7-normalized"
cd "$HOME/v7-normalized"
lake exe cache get
lake build Bridges.Normalized.Audit
lake env lean Bridges/Normalized/Audit.lean
```

[stage.py](stage.py) checks [sources.json](sources.json) for the additional
33 ANNS, 20 ANNSUeda and 377 Ueda modules, using the base hash convention.
It delegates base verification and staging to [prepare.py](../prepare.py).
[Audit](Audit.lean) displays the hypotheses and checks all 62 additional
declarations. Their axiom dependencies are confined to `propext`,
`Classical.choice` and `Quot.sound`.
