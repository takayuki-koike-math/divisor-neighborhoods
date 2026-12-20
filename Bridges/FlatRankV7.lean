module

public import Bridges.LineClass
public import ANNS.ChapterII.RankDescentLine

/-!
# The rank-one frames of the flat line in v7

Use the original local bases of the descended line to calculate the
single entry in the matrix convention of ANNS II.3.
-/

@[expose] public section
noncomputable section
open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

namespace DivisorNeighborhoods.Lecture.Line.Unitary
open ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

variable {X : RingedSpace.{0}} (d : System X)

/-- The original local frames in the rank-one matrix convention. -/
def rankFrames : RankDescent.Frames d.sheaf 1 where
  I := d.I
  U := d.U
  cover := d.cover
  e i := {
    coord := fun {T} h => (Framing.coord (d.atlas.basis i) h).trans
      (RankDescent.singleton T).symm
    res := fun h k s _ => val_res (d.atlas.basis i) h k s
  }

/-- This identification preserves the transitions on every subopen. -/
theorem rankEntry (i j : d.I) {T : Opens X} (hi : T ≤ d.U i) (hj : T ≤ d.U j) :
    ((rankFrames d).transition.g i j hi hj).val 0 0 = d.atlas.g i j hi hj := by
  rw [(rankFrames d).transition_g]
  exact (((rankFrames d).e i).line_change ((rankFrames d).e j) hi hj).symm.trans
    (d.atlas.coeff_g i j hi hj)

end DivisorNeighborhoods.Lecture.Line.Unitary
