# Lemma 3.1 and Theorem 1.2 with the ANNS Chapter V potential

The smaller build uses the ANNS development snapshot `two-1`. The
[marked suspension](#the-marked-suspension-and-the-potential-in-3) uses
`annular-preview-1` and `cross-1`. The paper's
ordinary build and [base verification](../README.md) are unchanged.
The extension results of Section 4 are independent of this directory.

For the final statement, see [all three assertions of Theorem 1.2](#all-three-assertions-of-theorem-12).
The earlier steps below list their own intermediate hypotheses.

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

## The marked suspension and the potential in §3

The optional larger build uses the ANNS research snapshot
`annular-preview-1`. Its suspension is a **fixed** complex surface.
The statements in this subsection take the threefold and the tubes
as inputs. The next subsection constructs the threefold.

* [UedaPotential](UedaPotential.lean) applies
  `ANNS.ChapterV.theorem_4_6_normalized` directly to the given fiber.
  Its hypotheses are verified using the retraction, compactness,
  [connectedness](FlatSystem.lean) and finite type. This removes the
  potential input even from the formulation without period labels.
* [MarkedModel](MarkedModel.lean) specializes ANNS IV.7 to $\tau=i$
  and $f_\lambda(w)=\lambda w+w^2$. In the additive presentation the
  two oriented generators have holonomy $\mathrm{id}$ and $f_\lambda$.
  The normal power criterion agrees with `TorsionNormal`. At a root of
  unity the calculation of the degree in v7 gives the nonidentity
  iterate needed by `Data.finite_type_of_iterate`.
* The three possibilities in `SuspensionChange` do not determine which
  period acts nontrivially. [StripMarking](StripMarking.lean) records this
  gluing information in `PeriodMarking D`. In the lifted elliptic
  coordinate a real displacement preserves the transverse coordinate.
  If one lift is a period $i$ above another, its transverse coordinate
  maps to the lower one by $f_\lambda$. This is the orientation of the
  ANNS relation. The marked patches cover the zero section.
* [LiftChart](LiftChart.lean) restricts a threefold chart to the actual
  fiber and proves holomorphicity in both directions. The
  [square periods](SquarePeriods.lean) and [projection of the center](CenterProjection.lean)
  give the required bijection on the curves. [SheetGlue](SheetGlue.lean)
  constructs the neighborhood isomorphism. No common invariant disk
  for the iterates of the polynomial is used.
* [ChartPull](ChartPull.lean) transports ideal powers and exact unitary
  equations by a local biholomorphism. [MarkedType](MarkedType.lean)
  identifies the finite type on the actual fiber and proves the
  implication needed at the end of §3. A linearizing coordinate would
  give exact unitary changes of defining functions by ANNS
  `Data.exact_linear`, hence a flat neighborhood.

[MarkedMotion](MarkedMotion.lean) constructs the metric and transport from
the given tube family. In [MarkedBasis](MarkedBasis.lean),
`theorem_1_2_first_two` gives the open dense sets of Lemma 3.1 and
a dense set of parameters satisfying (1) and (2). Its inputs include
the marked gluing, the family of closed disk bundles and its embedding
with the specified open fiber interiors. In
[MarkedApplication](MarkedApplication.lean), `theorem_1_2_of_marking`
retains the implication of Koike–Ogawa Theorem 1.5 used in (3), in
the form of finiteness on the curve. The subsequent local upper bound
follows from continuity and compactness.

## Construction of the threefold in §3

[FamilyApplication](FamilyApplication.lean) now supplies both
`SuspensionCharts` and `PeriodMarking` in the proof of Theorem 1.2.
In the namespace `DivisorNeighborhoods.Gamma.Family` the following
declarations take **no gluing or tube assumptions**.

* [JointQuadratic](JointQuadratic.lean) uses $3/4 < |λ| < 5/4$ and
  $|w| < 1/4$. The transverse polynomial $λw+w^2$ is injective and
  noncritical on this common disc. Completing the square proves joint
  openness. [FamilyGerm](FamilyGerm.lean) makes the disc the exact
  domain of an ANNS `Germ` at every parameter.
* [FamilyWindow](FamilyWindow.lean) proves that saturation of an open
  set is open, including at the seam that requires an inverse branch.
  We impose no invariance of the disc under the polynomial.
  [FamilyQuotient](FamilyQuotient.lean) uses `Data.related_trans`
  on the slices. The open quotient and closed relation give a
  Hausdorff, second-countable, σ-compact total space.
* [FamilyLift](FamilyLift.lean) and [FamilyCoordinates](FamilyCoordinates.lean)
  lift the elliptic coordinate through the chosen representative.
  [PeriodChange](PeriodChange.lean) selects the change of sheet by the
  displacement of the lifts. [FamilyCharts](FamilyCharts.lean) constructs
  `charts` and `marking`. The previous descent proof now gives the complex
  threefold, the holomorphic submersion onto the annulus and the product
  divisor, summarized by `threefold`.
* [FamilySlice](FamilySlice.lean) identifies the **whole** topological
  fiber with the ANNS IV.7 quotient on the common disc.
  [FamilyFiber](FamilyFiber.lean) proves `fiber_biholo` for the complex
  structure induced from the threefold, including the correspondence
  of the curves. [FamilyProjection](FamilyProjection.lean) constructs
  the retraction onto the elliptic curve and local holomorphic sections
  through all points. The ANNS generator returns are the identity and
  $w ↦ λw+w^2$.

`Family.first_two` and `Family.theorem_1_2` still take the family of
closed disk bundles, an embedding into this threefold and the equality
of the interiors with the intersections of a common open set with the
fibers over the unit circle. The latter theorem also retains the
Koike–Ogawa implication for (3). The parametrized gluing and its
period labels have been discharged in both statements.

## Uniform closed tubes and the selected example

The namespace `DivisorNeighborhoods.Gamma.Family.Tubes` specializes
[FamilyApplication](FamilyApplication.lean) to the embedded closed
disc bundles constructed here. See [GammaExample](GammaExample.lean).

* `lemma_3_1_and_density` gives the open dense sets of §3 and the
  dense set of parameters used to choose the example.
* `first_two` has no hypotheses. It gives a connected noncompact
  complex surface with a smooth elliptic curve, vanishing integral
  normal Chern class, infinite type, no flat neighborhood and the
  relatively compact domains of (2), including connectedness and
  strict pseudoconcavity of the boundary.
* `theorem_1_2` records exactly where (3) uses the finiteness
  consequence of Koike–Ogawa 1.5 on that example. The passage to a
  uniform upper bound near the curve uses compactness and continuity.

### Choosing the tubes in lines 862–871

The disc coordinate below only selects the outer boundary. The
function $ρ$ in the proof of Lemma 3.1 is still the rescaled squared
norm of the canonical section, as in v7.

In the strip coordinates $(a,λ,w)$ take a smooth cutoff $t=χ(\operatorname{Im}a)$
equal to zero below height $1/4$ and one above $3/4$. Set

$
u=(1+(|λ|-1)t)\left(w+\frac{t}{λ}w^2\right).
$

At the lower seam $u=w$. At the upper seam
$u=(|λ|/λ) f_λ(w)$. Hence $|u|$ agrees across the identification.
[DiskBlend](DiskBlend.lean) proves this on the annulus.
[DiskRoot](DiskRoot.lean) and [DiskSmooth](DiskSmooth.lean) give the
inverse on $|u|≤1/32$ by the square root branch at one, jointly smooth
in all variables up to the boundary. The construction is smooth in
the base variables and makes no holomorphic linearization assumption.

[DiskRadius](DiskRadius.lean) descends $32|u|$ to the quotient.
[DiskSeam](DiskSeam.lean) shows that every point of radius at most one
has a representative in each applicable strip chart.
[DiskCoordinates](DiskCoordinates.lean) proves the inverse laws.
[DiskAtlas](DiskAtlas.lean) and [ClosedFamily](ClosedFamily.lean) give
the local trivializations over $E × \mathrm U(1)$ and the embedding.
[DiskInteriors](DiskInteriors.lean) proves compactness of the outer
boundaries, disjointness from the divisor and the common open
restriction used for every fiber.

[TubeNormal](TubeNormal.lean) pulls back the derivative cocycle by the
biholomorphic identification of pairs. ANNS IV.7 `Data.normal_chern`
and II.3 `ContinuousAtlas.pull_chern` give vanishing on the curve in
the chosen tube. This uses two more modules of the same pinned ANNS
archive, `NormalGauge` and `NormalChern`.

## Finiteness on the curve in Theorem 1.2(3)

The conditional proof in [KOExample](KOExample.lean) gives `Tubes.theorem_1_2_from_dynamics`.
It uses the **same** parameter, surface, curve and tube as (1) and (2).
For the non-linearizable germ with irrational multiplier chosen in §3,
this proof of (3) uses [`PerezMarco`](Recurrence.lean). This
one-variable statement contains no hypothesis on a function on the surface.

In every disk about zero there is a nontrivial compact set $K$ invariant
under $f_\lambda(w)=\lambda w+w^2$, with $0\in\partial K$. The input
asks for a dense two-sided orbit on the boundary and for arbitrarily late
returns of each boundary point to each of its neighborhoods. These are
the parts of [Koike–Ogawa](https://arxiv.org/abs/1808.10219), Theorem
1.4(i),(iii),(iv) and the recurrence cited in §5 as [P3, Corollaire 1],
used here. They are explicit hypotheses. The proof specializes §5 to
the two generators of v7, lines 979–988. The first generator already
has identity holonomy.

* [Invariance](Invariance.lean) and [Recurrence](Recurrence.lean) give
  bijectivity on the boundary and a nonzero starting point with dense
  forward orbit. [HedgehogOrbit](HedgehogOrbit.lean) finds a finite orbit
  segment with both ends bounded away from zero and an intermediate
  iterate arbitrarily close to zero.
* [StripPull](StripPull.lean) derives the [disc tests](StripTest.lean)
  from the original psh hypothesis and the ANNS suspension charts.
  [StripBounds](StripBounds.lean) uses the fundamental square to choose
  the radius and the bounds on the two end circles.
* [StripIndices](StripIndices.lean) and [LeafCylinder](LeafCylinder.lean)
  check that adjacent lifts agree across the seams. The [periodic
  maximum principle](CylinderMaximum.lean) then bounds the intermediate
  value. Continuity rules out $+\infty$ over the origin.
* [PuncturedDisc](PuncturedDisc.lean) and [Propagate](Propagate.lean)
  give the transverse circle estimate and show that the locus of
  finite values on the zero section is both open and closed.
  [CurveFiniteness](CurveFiniteness.lean) proves
  `koike_ogawa_finite` for the marked pair. Compactness gives the
  bound on a neighborhood. Only this consequence of Theorem 1.5 is used.

## All three assertions of Theorem 1.2

The entry point is [CycleExample](CycleExample.lean),
`DivisorNeighborhoods.Gamma.Family.Tubes.theorem_1_2_v7`. It gives one
connected noncompact surface and one smooth elliptic curve satisfying
(1), (2) and (3) without additional hypotheses. The imports of this
statement do not include `KOExample`, `Recurrence` or `HedgehogOrbit`.

The proof makes a more specific choice inside the Baire intersection
of §3. The statement is existential. We do not assert the small-cycle
condition for every parameter in that intersection.

1. [CycleChoice](CycleChoice.lean) and [SmallCycles](SmallCycles.lean)
   keep all the open conditions $G_j$ in the paper. Following
   [Ueda, §5, no. 4](https://doi.org/10.1215/kjm/1250521670), for each
   $e=1/(j+1)$ also require some $m>0$ with
   $|\lambda^m-1|<(e/2^m)^{2^m-1}$. Each condition is open and contains
   every root of unity. The product of the roots of
   $(f_\lambda^m(w)-w)/w$ gives a nonzero periodic orbit inside the
   disk of radius $e$ for a non-root parameter.
2. In the same choice, omit the countably many algebraic parameters.
   [TranscendentalCycle](TranscendentalCycle.lean) checks that the
   multiplier $d$ at a nonzero periodic point cannot have modulus one.
   A field embedding sends $\lambda$ to $100\lambda$ and therefore
   $\overline{\lambda}=1/\lambda$ to $1/(100\lambda)$. The two
   transported nonzero cycles are expanding by direct estimates.
   This contradicts the transported equality $d\overline d=1$.
   Only polynomial identities are transported.
3. Use the compact leaf argument of
   [Koike, Forum Math., Remark 3.4](https://doi.org/10.1515/forum-2018-0228)
   in the actual suspension of §3. The first generator is the identity.
   [CyclePair](CyclePair.lean) uses the analytic inverse from ANNS to
   reverse the second generator in the attracting case.
   [CycleTrap](CycleTrap.lean) keeps one half-orbit in a compact annulus.
   In the expanding direction, [CycleExit](CycleExit.lean) uses Cauchy's
   estimate to obtain nearby points leaving a fixed disk.
4. [CycleSegments](CycleSegments.lean) keeps the evaluation point fixed
   while extending the cylinder in the contracting direction.
   [AffineCylinder](AffineCylinder.lean) and [AffineLeaf](AffineLeaf.lean)
   compare the two boundary bounds by a harmonic affine function of the
   height. In [CycleBound](CycleBound.lean) the contribution of the
   cycle-dependent bound tends to zero. The fixed outer bound contradicts
   blow-up over the origin in [ForumFiniteness](ForumFiniteness.lean).
   The transverse disc and compactness arguments above finish (3).

This use of Remark 3.4 proves the needed estimate directly in degree
two. It does not assume a general theorem on the number of nonrepelling
cycles. The general Pérez-Marco results remain separate from this proof.

## Reproducing the marked verification

Use the same base checkouts as below and these two separate ANNS research
inputs. They are not bundled here.

| Source archive | SHA-256 |
|---|---|
| `anns-ueda-annular-preview-1.zip` | `0e5e0c10a29d870d3d82c16dfa4f792499b500ffba2e3d501d896c4538981e81` |
| `anns-chapter-iii-cross-1.zip` | `35d597ae72efd536e60646f9dc93c86ad9fd8ccb0598a0f1dcda5c1ecdd622ea` |

Pass the directory containing `ANNSUeda` and `ANNSUedaBridge` to
`--growth` and the unpacked directory containing `ANNS/ChapterIII` to
`--cross`. The latter option enables the marked modules.
[sources-marked.json](sources-marked.json) pins the additional source
closure. It includes the old inputs used by the smaller build.

```sh
python3 -B Bridges/Normalized/stage.py \
  --anns /sources/anns-lean \
  --ueda /sources/ueda-type-linearization-for-singular-curves \
  --growth /sources/annular-preview-1 \
  --cross /sources/anns-chapter-iii \
  --dest "$HOME/v7-marked"
cd "$HOME/v7-marked"
lake exe cache get
lake build Bridges.Normalized.MarkedAudit
lake env lean Bridges/Normalized/MarkedAudit.lean
lake build Bridges.Normalized.FamilyAudit
lake env lean Bridges/Normalized/FamilyAudit.lean
lake build Bridges.Normalized.TubeAudit
lake env lean Bridges/Normalized/TubeAudit.lean
lake build Bridges.Normalized.KOAudit
lake env lean Bridges/Normalized/KOAudit.lean
lake build Bridges.Normalized.CycleAudit
lake env lean Bridges/Normalized/CycleAudit.lean
```

[MarkedAudit](MarkedAudit.lean) displays the ANNS inputs, the period
condition and the conclusions. It checks the axiom dependencies of
41 declarations. [FamilyAudit](FamilyAudit.lean) checks the 113 new
public declarations of the family construction and the three existing
coordinate lemmas now shared with [LiftChart](LiftChart.lean).
[TubeAudit](TubeAudit.lean) checks the 100 declarations for the closed
tubes, Chern class and selected example. [KOAudit](KOAudit.lean) checks the
28 declarations of the conditional proof. [CycleAudit](CycleAudit.lean)
checks 27 declarations including the unconditional Theorem 1.2.

## Reproducing the smaller verification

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
