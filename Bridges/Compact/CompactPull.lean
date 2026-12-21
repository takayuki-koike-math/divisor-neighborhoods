module

public import Bridges.FlatExtensionV7
public import ANNS.ChapterII.FramePullbackTransition

/-!
# The coefficients of the restricted flat frames

Use the pullback of the rank-one frames from ANNS II.3.103–104.
On the full preimage of an overlap the transition is the image under
the map of structure sheaves. Its value on each smaller open is the
phase of the original flat transition at the image point.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven.CompactFlat
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ANNS.ChapterIII.ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent
open OrderedCech.Comparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5400

variable {T R : LocRingSpC} (f : T ⟶ R) {M : Modules.Mod R.space.toRingedSpace}
    (u : SpaceBundle.Flat.Structure R M 1)

abbrev underMap : T.space.toRingedSpace ⟶ R.space.toRingedSpace :=
  InducedCategory.homMk f.val.toHom

abbrev pulledFrame := (FramePullback.frames (underMap f) u.frames).line

private theorem g_coeff {S : RingedSpace.{0}} {N : Modules.Mod S}
    (c : Framing N) (i j : c.I) {U : Opens S} (hi : U ≤ c.family i) (hj : U ≤ c.family j) :
    c.atlas.g i j hi hj = Frame.coeff (c.frame i) (c.frame j) hi hj :=
  congrArg (fun z => (unitSection S U z).toMul.val) (c.edge_a i j hi hj)

theorem pulled_transition (i j : u.frames.I) {V : Opens R.space}
    (hi : V ≤ u.frames.U i) (hj : V ≤ u.frames.U j) :
    (pulledFrame f u).atlas.g i j
      (FramePullback.le (underMap f) hi) (FramePullback.le (underMap f) hj) =
      FramePullback.ringMap (underMap f) V (u.frames.line.atlas.g i j hi hj) := by
  rw [g_coeff,g_coeff]
  exact FramePullback.line (underMap f) u.frames i j hi hj

theorem pulled_value (i j : u.frames.I) {U : Opens T.space}
    (hi : U ≤ (pulledFrame f u).family i) (hj : U ≤ (pulledFrame f u).family j) (x : U) :
    T.value x ((pulledFrame f u).atlas.g i j hi hj) =
      (Lecture.Line.Unitary.phase u).toComplex _ i j (f.val.base x.val) := by
  let V := u.frames.U i ⊓ u.frames.U j
  have h : V ≤ u.frames.U i := inf_le_left
  have k : V ≤ u.frames.U j := inf_le_right
  let b := FramePullback.le (underMap f) h
  let c := FramePullback.le (underMap f) k
  have l : U ≤ PullbackStalk.preimage (underMap f) V := fun _ hx => ⟨hi hx,hj hx⟩
  let y : V := ⟨f.val.base x.val,l x.property⟩
  refine (congrArg (T.value x) ((pulledFrame f u).atlas.g_res i j b c l).symm).trans ?_
  refine (value_res (R := T) l _ x).trans ?_
  rw [pulled_transition f u i j h k]
  exact (LocRingSpC.remark_3_95 f (V := V) ⟨x.val,l x.property⟩ _).trans
    (Lecture.Line.Unitary.phase_apply u i j h k y).symm

end DivisorNeighborhoods.VersionSeven.CompactFlat
