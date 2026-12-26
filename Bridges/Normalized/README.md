# Lemma 3.1 and Theorem 1.2

[Theorem12](Theorem12.lean) proves the [three assertions of Theorem 1.2](#all-three-assertions-of-theorem-12) for **one pair**. [GammaExample](GammaExample.lean) gives the open dense sets in Lemma 3.1. The proof uses [ANNS v0.89.0](https://github.com/takayuki-koike-math/anns-lean/tree/v0.89.0) for smooth curves, the [marked suspension](https://github.com/takayuki-koike-math/anns-lean/blob/v0.89.0/docs/SUSPENSION.md) and the normalized potential. [Theorem 1.3(2)](../FiniteGrowth.lean) shares the coordinate changes and transverse equation lemmas.

The [paper](https://arxiv.org/abs/2612.26812) invokes Koike–Ogawa, Theorem 1.5, for (3). The final Lean proof makes a choice within the same Baire intersection to give a direct proof for the selected example. [KOExample](KOExample.lean) records a separate conditional argument using Pérez-Marco. See [verification](#verification) for the audit of each step.

## From the normalized potential to Lemma 3.1

In [Expression](Expression.lean), `Gamma.expression_at_of_normalized`
gives the local formula in the proof of Lemma 3.1 for the supplied function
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

[Application](Application.lean) combines a finite subcover with the
normalization of the tubular radius. In `DivisorNeighborhoods.Gamma`,
`NormalizedPotential.finiteTypeData` gives the level sets and the boundary
estimates. `lemma_3_1_of_normalized` then uses a family of tubes and the
transport between fibers to obtain the open dense sets $G_j$ containing
all roots of unity. [UedaPotential](UedaPotential.lean) supplies the
two properties of the same function from ANNS V.4.6.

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
`theorem_1_2_of_anns`, which apply this comparison on each fiber.

## Tubular coordinates in Lemma 3.1

[SuspensionTube](SuspensionTube.lean) proves `theorem_1_2_with_tube`.
It constructs `LocalLineTube` on each fiber, using order one.
These coordinates let us pass from the normal quadratic term to the
connected level set in Lemma 3.1. The uniform family of closed tubes
used to compare different parameters is constructed [below](#uniform-closed-tubes-and-the-selected-example).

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

## The marked suspension and the potential in §3

ANNS IV.7 constructs a suspension for a fixed germ. First compare one
fiber with that surface, keeping track of the two generators. The
following section constructs the threefold and the marking.

* [UedaPotential](UedaPotential.lean) applies
  `ANNS.ChapterV.theorem_4_6_normalized` directly to the given fiber.
  Its hypotheses are verified using the retraction, compactness,
  [connectedness](FlatSystem.lean) and finite type. The proof works
  before a choice of period labels.
* [MarkedModel](MarkedModel.lean) specializes ANNS IV.7 to $\tau=i$
  and $f_\lambda(w)=\lambda w+w^2$. In the additive presentation the
  two oriented generators have holonomy $\mathrm{id}$ and $f_\lambda$.
  The normal power criterion agrees with `TorsionNormal`. At a root of
  unity, each positive iterate has degree greater than one. This gives
  the nonidentity condition in `Data.finite_type_of_iterate`.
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
a family of tubes. [MarkedBasis](MarkedBasis.lean) uses these to prove
the open dense conditions of Lemma 3.1. In
[MarkedApplication](MarkedApplication.lean), `theorem_1_2_of_marking`
reduces (3) to finiteness on the curve.

## Construction of the threefold in §3

[FamilyApplication](FamilyApplication.lean) supplies both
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
  `charts` and `marking`. The descent proof gives the complex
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

`Family.first_two` and `Family.theorem_1_2` apply the construction to
a family of closed disc bundles embedded in the threefold. Its
interiors must be the intersections of one open set with the
fibers over the unit circle.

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

### Choosing the tubes over the unit circle

The disc coordinate below selects the outer boundary. The function
$\rho$ in Lemma 3.1 is the rescaled squared norm of the canonical section.

In the strip coordinates $(a,\lambda,w)$ take a smooth cutoff $t=\chi(\operatorname{Im}a)$
equal to zero below height $1/4$ and one above $3/4$. Set

$$
u=(1+(|\lambda|-1)t)\left(w+\frac{t}{\lambda}w^2\right).
$$

At the lower seam $u=w$. At the upper seam
$u=(|\lambda|/\lambda) f_\lambda(w)$. Hence $|u|$ agrees across the identification.
[DiskBlend](DiskBlend.lean) proves this on the annulus.
[DiskRoot](DiskRoot.lean) and [DiskSmooth](DiskSmooth.lean) give the
inverse on $|u|\leq 1/32$ by the square root branch at one, jointly smooth
in all variables up to the boundary. The construction is smooth in
the base variables and makes no holomorphic linearization assumption.

[DiskRadius](DiskRadius.lean) descends $32|u|$ to the quotient.
[DiskSeam](DiskSeam.lean) shows that every point of radius at most one
has a representative in each applicable strip chart.
[DiskCoordinates](DiskCoordinates.lean) proves the inverse laws.
[DiskAtlas](DiskAtlas.lean) and [ClosedFamily](ClosedFamily.lean) give
the local trivializations over $E\times\mathrm U(1)$ and the embedding.
[DiskInteriors](DiskInteriors.lean) proves compactness of the outer
boundaries, disjointness from the divisor and the common open
restriction used for every fiber.

[TubeNormal](TubeNormal.lean) pulls back the derivative cocycle by the
biholomorphic identification of pairs. ANNS IV.7 `Data.normal_chern`
and II.3 `ContinuousAtlas.pull_chern` give vanishing on the curve in
the chosen tube.

## Conditional proof of finiteness in Theorem 1.2(3)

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
the two generators of the suspension in §3. The first generator already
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

The entry point is [Theorem12](Theorem12.lean),
`DivisorNeighborhoods.Gamma.Family.Tubes.theorem_1_2_anns`. It gives one
connected noncompact surface and one smooth elliptic curve satisfying
(1), (2) and (3) without additional hypotheses. The imports of this
statement do not include `KOExample`, `Recurrence` or `HedgehogOrbit`.

For (1), [NormalDegree](NormalDegree.lean) glues a holomorphic line
on the induced curve using the transverse derivatives from [TubeNormal](TubeNormal.lean).
It identifies the integral Chern class of this line and proves vanishing of
both the ANNS algebraic degree and the degree evaluated on any oriented triangulation.
[GammaClass](GammaClass.lean) uses ANNS IV.8.5 and a common refinement
of defining systems. For every order-one presentation, its ANNS predicate
`System.Gamma` is equivalent to infinite type and the absence of a flat neighborhood.
[Theorem12](Theorem12.lean) applies both results to the same curve as
[CycleExample](CycleExample.lean).

The proof makes a more specific choice inside the Baire intersection
of §3. The existence statement requires a single parameter with all
three properties.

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

## The two consequences following Theorem 1.2

[AfterTheorem12](AfterTheorem12.lean) proves
`Gamma.Family.Tubes.theorem_1_2_with_neighborhood` in the
`DivisorNeighborhoods` namespace. It gives (1)–(3) and
`NeighborhoodConclusion` for the same pair, with no hypotheses.

* **The form at the end of §3.** [StripPotential](StripPotential.lean)
  lifts the elliptic coordinate to $a$ and writes the squared transverse
  radius $\rho$ in the local equation $w$. On overlaps the lifts differ
  locally by a constant. [TubeLevi](TubeLevi.lean) uses the ANNS Levi
  product formulas. At $w=0$ the transverse term is a positive multiple
  of $|dw|^2$, and the base term supplies $|da|^2$.
  [LocalKahler](LocalKahler.lean) glues the local forms on an open set
  where they are positive. [TubeKahler](TubeKahler.lean) restores the
  factor $2\pi$ in the project's normalization of $dd^c$. The resulting
  form has local expression $i\partial\bar\partial(|a|^2+\rho)$.
* **Theorem 1.1 on the smaller surface.** Choose a connected neighborhood
  $W$ from (2) inside this open set. [RestrictSquare](RestrictSquare.lean)
  and [RestrictGamma](RestrictGamma.lean) restrict the projection, the
  section and the defining systems to $W$. A flat neighborhood there would
  give one on the original surface. [NoPseudoconvex](NoPseudoconvex.lean)
  constructs the reduced divisor and identifies its restricted line with
  the unitary transitions of an order-one system. The equality case of
  [Theorem 1.1](../AfterTheorem11.lean) would give exactly linear defining
  equations, contradicting class $(\gamma)$.
* **Scope.** For any open neighborhood $\Omega$ of the curve in $W$ with
  compact closure in $W$, local pseudoconvexity fails.
  [Component](Component.lean) passes the local Stein condition to the
  component containing the curve. The nonempty boundary given by (2)
  ensures that $W$ is noncompact, so the compact closure has nonempty
  exterior in $W$.

## Nonexistence from Theorem 1.2 (3)

[NoDivergentPSH](NoDivergentPSH.lean) proves
`Gamma.Family.Tubes.theorem_1_2_with_consequences`. It retains (1)–(3)
and the two neighborhood conclusions for the same pair and adds the
following assertion, with no additional hypotheses.

For every open neighborhood $V$ of $C$, no continuous plurisubharmonic
function $\Phi:V\setminus C\to\mathbb R$ tends to $+\infty$ along $C$.

1. `DivergesAlong` uses every sequence in $V\setminus C$ approaching
   $C$, as in the paper. The lemma `divergesAlong_iff` identifies this
   condition with convergence along the neighborhood filter pulled back
   to the punctured open surface.
2. The holomorphic disc test on that surface uses the ANNS open atlas
   and subharmonicity from ANNS I.9. The coordinate identity in
   [OpenAtlas](../OpenAtlas.lean) transfers the test to discs in the
   ambient surface with image in $V\setminus C$.
3. Set $\Phi=+\infty$ on $C$. The lemma `continuousOn_extendTop`
   proves continuity in the order topology. The upper bound in (3)
   excludes $+\infty$ at each point of $C$ by
   [BoundedPSH.ne_top](../../DivisorNeighborhoods/Gamma.lean).
   Thus the strongly pseudoconcave boundaries in (2) cannot be levels of
   a function satisfying this divergence condition. The last implication
   is `NoDivergentPSH.no_boundary_level`.

## Verification

Follow the [manifold build instructions](../README.md#reproduce-the-optional-build).
The [preparation script](../prepare.py) verifies the ANNS v0.89.0 imports
against [the same source hashes](../sources.json) as the other sections.
In the prepared workspace, build and inspect the following eight audits.

| File | What to inspect |
| --- | --- |
| [Audit](Audit.lean) | Normalized potential, Ueda type and tubular coordinates on a fixed fiber |
| [MarkedAudit](MarkedAudit.lean) | Period labels, holonomy and finite type |
| [FamilyAudit](FamilyAudit.lean) | Joint gluing and identification of the fibers |
| [TubeAudit](TubeAudit.lean) | Closed tubes, normal Chern class and the example in (1) and (2) |
| [KOAudit](KOAudit.lean) | The dynamical hypothesis in the conditional proof of (3) |
| [CycleAudit](CycleAudit.lean) | Small cycles and the existence theorem for (1)–(3) |
| [Theorem12Audit](Theorem12Audit.lean) | ANNS normal degree, class comparison and the combined theorem |
| [AfterTheorem12Audit](AfterTheorem12Audit.lean) | Kähler form, exclusion of locally pseudoconvex neighborhoods and nonexistence from (3) |

```sh
lake build Bridges.Normalized.Audit Bridges.Normalized.MarkedAudit \
  Bridges.Normalized.FamilyAudit Bridges.Normalized.TubeAudit \
  Bridges.Normalized.KOAudit Bridges.Normalized.CycleAudit Bridges.Normalized.Theorem12Audit \
  Bridges.Normalized.AfterTheorem12Audit
for name in Audit MarkedAudit FamilyAudit TubeAudit KOAudit CycleAudit Theorem12Audit AfterTheorem12Audit
do
  lake env lean "Bridges/Normalized/$name.lean" || exit 1
done
```
