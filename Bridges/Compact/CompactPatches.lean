module

public import Bridges.FlatExtensionV7

/-!
# The local frames of the unitary extension in the ambient manifold

The open subset is already the domain of the extended flat line.
The identity on that open set lets us reuse the existing change of
base for locally constant cocycles without choosing a map to the support.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven.CompactFlat
open ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open Set TopologicalSpace CategoryTheory Opposite
open Lecture.Line.Unitary
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {V : Opens A.object.space} {M : Modules.Mod (A.object.restrict V).space.toRingedSpace}
    (u : SpaceBundle.Flat.Structure (A.object.restrict V) M 1)

def onSelf (W : Opens X) : Retraction (W : Set X) where
  domain := W
  inside := Subset.rfl
  map := id
  cont := continuous_id
  fixed _ := rfl

/-- The frame opens as subsets of the original manifold. -/
def patches : u.frames.I → Set X :=
  (onSelf (X := X) V).patch u.frames.U

theorem opened (i : u.frames.I) : IsOpen (patches u i) :=
  (onSelf (X := X) V).opened u.frames.U i

theorem neighborhood : (⋃ i, patches u i) = V.carrier :=
  (onSelf (X := X) V).union u.frames.U u.frames.cover

theorem patch_iff (i : u.frames.I) (x : V) :
    x.val ∈ patches u i ↔ x ∈ u.frames.U i :=
  (onSelf (X := X) V).slice u.frames.U i x

/-- Circle transitions on the overlaps of the ambient patches. -/
def transitions : Ueda.Flat.Cocycle (patches u) :=
  (onSelf (X := X) V).pull u.frames.U (phase u)

theorem transition_apply (i j : u.frames.I) (x : V)
    (hi : x.val ∈ patches u i) (hj : x.val ∈ patches u j) :
    (transitions u).toComplex _ i j x.val = (phase u).toComplex _ i j x :=
  (onSelf (X := X) V).agrees u.frames.U (phase u) i j x hi hj

end DivisorNeighborhoods.VersionSeven.CompactFlat
