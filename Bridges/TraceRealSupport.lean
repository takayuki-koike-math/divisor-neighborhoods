module

public import Bridges.TraceFlatGauge
public import Bridges.TraceUnitarySupport
public import Bridges.FlatRetractionV7
public import ANNS.ChapterIII.AtlasContractible

/-! # The real first Chern class of the restricted divisor line

Keep the two cohomology groups separate. For a singular support the map
from sheaf to singular cohomology is used only in the stated direction.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory TopologicalSpace
open ANNS ANNS.ChapterII ANNS.AlgebraicTopology
open CousinData
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ContinuousAtlas BaseMap
attribute [local instance] OrderedCech.has_ext

namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture RealClass Set
open scoped Topology Manifold ContDiff
set_option maxRecDepth 6400

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (p : A.Pure n) (D : Weil.Divisor A.object)
    (hd : Weil.Effective D) (hk : IsCompact (supportOf A D))

/-- Real first Chern class in constant-sheaf cohomology. -/
def RealChernZero : Prop :=
  letI := p.charted
  let Y := supportOf A D
  letI : CompactSpace Y := isCompact_iff_compactSpace.mp hk
  let W := WeilFrames.choose A hd
  let c := onSet (W.frames.bundle p) W.cover Y
  Sheaf.H.map (coefficient (TopCat.of Y) (fromInteger ℝ 1)) 2
    (chern (X := TopCat.of Y) c) = 0

/-- Real first Chern class in ordinary singular cohomology. -/
def SingularRealChernZero : Prop :=
  letI := p.charted
  let Y := supportOf A D
  letI : CompactSpace Y := isCompact_iff_compactSpace.mp hk
  let W := WeilFrames.choose A hd
  let c := onSet (W.frames.bundle p) W.cover Y
  Integral.SimplicialCochains.ordinaryCoefficientMap (SmallSingular.singular (TopCat.of Y))
    (fromInteger ℝ 1) 2 (singularChern (X := TopCat.of Y) c) = 0

/-- The comparison needed in degree two only. -/
def ComparesInDegreeTwo (Y : Set X) (hY : IsCompact Y) : Prop :=
  letI : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  Function.Injective (SingularEdge.sheafMap (TopCat.of Y) ℝ 2)

theorem real_to_singular (h : RealChernZero p D hd hk) : SingularRealChernZero p D hd hk := by
  let := p.charted
  let : CompactSpace (supportOf A D) := isCompact_iff_compactSpace.mp hk
  let W := WeilFrames.choose A hd
  let c := onSet (W.frames.bundle p) W.cover (supportOf A D)
  exact (comparison_real (X := TopCat.of (supportOf A D)) c).symm.trans
    ((congrArg (SingularEdge.sheafMap (TopCat.of (supportOf A D)) ℝ 2) h).trans (map_zero _))

theorem real_of_singular (hi : ComparesInDegreeTwo (supportOf A D) hk)
    (h : SingularRealChernZero p D hd hk) : RealChernZero p D hd hk := by
  let := p.charted
  let : CompactSpace (supportOf A D) := isCompact_iff_compactSpace.mp hk
  let W := WeilFrames.choose A hd
  let c := onSet (W.frames.bundle p) W.cover (supportOf A D)
  exact (complex_zero_iff_real (X := TopCat.of (supportOf A D)) c).mp
    (complex_zero_of_singular_of_injective (X := TopCat.of (supportOf A D)) c hi h)

omit [SecondCountableTopology X] in
theorem compares_of_smooth (hs : IsSubmanifold A (supportOf A D)) :
    ComparesInDegreeTwo (supportOf A D) hk := by
  let : CompactSpace (supportOf A D) := isCompact_iff_compactSpace.mp hk
  exact (SingularEdge.sheafMap_bijective (X := TopCat.of (supportOf A D))
    hs.atlas.locally_contractible ℝ 2).injective

/-- Only the endpoint of the deformation retraction mentioned in the
introduction is used. No smooth structure on the support is required. -/
theorem compares_of_retraction (r : Line.Unitary.Retraction (supportOf A D)) :
    ComparesInDegreeTwo (supportOf A D) hk := by
  let : CompactSpace (supportOf A D) := isCompact_iff_compactSpace.mp hk
  let : LocallyCompactSpace X := A.locallyCompact
  let : LocallyCompactSpace r.domain := r.domain.isOpenEmbedding'.locallyCompactSpace
  let i : TopCat.of (supportOf A D) ⟶ TopCat.of r.domain :=
    TopCat.ofHom ⟨fun y => ⟨y.val,r.inside y.property⟩, continuous_subtypeVal.subtype_mk _⟩
  let f : TopCat.of r.domain ⟶ TopCat.of (supportOf A D) := TopCat.ofHom ⟨r.map,r.cont⟩
  apply comparison_injective_of_retract i f _ (A.openAtlas r.domain).locally_contractible
  ext y
  exact congrArg Subtype.val (r.fixed y)

/-- The actual holomorphic flat structure on the reduced support in
ANNS III.2.123 gives vanishing without a comparison hypothesis. -/
theorem real_of_unitary (hf : SpaceBundle.Flat.definition_2_123
    (Neighborhood.ideal A (supportOf A D) 0).object (Line.onDivisor p hd 0) 1) :
    RealChernZero p D hd hk := by
  let := p.charted
  let : CompactSpace (supportOf A D) := isCompact_iff_compactSpace.mp hk
  let W := WeilFrames.choose A hd
  let c := onSet (W.frames.bundle p) W.cover (supportOf A D)
  exact (complex_zero_iff_real (X := TopCat.of (supportOf A D)) c).mp
    (complex_zero_of_unitary (X := TopCat.of (supportOf A D)) c (unitary_of_definition_2_123 p hd hf))

theorem smoothFlatNear_of_real (h : RealChernZero p D hd hk) :
    letI := p.charted
    letI := p.complex ∞
    Nonempty (SmoothFlatNear ((WeilFrames.choose A hd).frames.bundle p) (supportOf A D)) := by
  let := p.charted
  let := p.complex ∞
  let : CompactSpace (supportOf A D) := isCompact_iff_compactSpace.mp hk
  let W := WeilFrames.choose A hd
  let c := onSet (W.frames.bundle p) W.cover (supportOf A D)
  exact smoothFlatNear_of_complex_zero (W.frames.bundle p) W.cover hk
    ((complex_zero_iff_real (X := TopCat.of (supportOf A D)) c).mpr h)

end DivisorNeighborhoods.Trace
