module

public import Bridges.LineClass

/-!
# The isomorphism on the reduced support in v7, lines 288–295

When the restricted transition functions coincide with the ones in
the fixed frames, glue the identity in coordinates using ANNS II.3.
This keeps the chosen identification with the divisor line on Y.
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

variable {X : RingedSpace.{0}} {M : Modules.Mod X} (c : Descent.Framing M) (d : System X)
    (f : d.I → c.I) (hf : ∀ i, d.U i ≤ c.family (f i))
    (he : ∀ i j {T : Opens X} (hi : T ≤ d.U i) (hj : T ≤ d.U j),
      d.atlas.g i j hi hj = c.atlas.g (f i) (f j) (hi.trans (hf i)) (hj.trans (hf j)))

def frameChange (i : d.I) {T : Opens X} (h : T ≤ d.U i) :
    sec d.sheaf T ≃ₗ[R X T] sec M T :=
  (Framing.coord (d.atlas.basis i) h).trans
    (Framing.coord (c.frame (f i)) (h.trans (hf i))).symm

private theorem change_apply (i : d.I) {T : Opens X} (h : T ≤ d.U i) (a : sec d.sheaf T) :
    frameChange c d f hf i h a =
      vec (c.frame (f i)) (h.trans (hf i)) (val (d.atlas.basis i) h a) := rfl

include he in
private theorem coeff_eq (i j : d.I) {T : Opens X} (hi : T ≤ d.U i) (hj : T ≤ d.U j) :
    coeff (d.atlas.basis i) (d.atlas.basis j) hi hj =
      coeff (c.frame (f i)) (c.frame (f j)) (hi.trans (hf i)) (hj.trans (hf j)) := by
  rw [d.atlas.coeff_g,he]
  exact congrArg (fun a => (unitSection X T a).toMul.val)
    (c.edge_a (f i) (f j) (hi.trans (hf i)) (hj.trans (hf j)))

include he in
def identifyFrames : LocalMap d.sheaf M d.U where
  map i _ h := (frameChange c d f hf i h).toLinearMap
  natural := by
    intro i D T h k a
    change resM k (frameChange c d f hf i h a) = frameChange c d f hf i (k.trans h) (resM k a)
    rw [change_apply,change_apply,← vec_res,val_res]
  agree := by
    intro i j T hi hj a
    apply (Framing.coord (c.frame (f i)) (hi.trans (hf i))).injective
    change val (c.frame (f i)) _ (frameChange c d f hf i hi a) =
      val (c.frame (f i)) _ (frameChange c d f hf j hj a)
    rw [Framing.val_change (c.frame (f i)) (c.frame (f j)) (hi.trans (hf i))
      (hj.trans (hf j)) (frameChange c d f hf j hj a),change_apply,change_apply,val_vec,val_vec,
      Framing.val_change (d.atlas.basis i) (d.atlas.basis j) hi hj a,coeff_eq c d f hf he]

/-- The restricted flat line is identified with the given line by its
prescribed local frames. -/
def frameIso : d.sheaf ≅ M :=
  (identifyFrames c d f hf he).iso d.cover (fun i _ h => (frameChange c d f hf i h).bijective)

/-- Coordinates agree on every subopen of each trivializing set. -/
theorem frameIso_coord (i : d.I) {T : Opens X} (h : T ≤ d.U i) (a : sec d.sheaf T) :
    val (c.frame (f i)) (h.trans (hf i)) ((frameIso c d f hf he).hom.val.app (op T) a) =
      val (d.atlas.basis i) h a := by
  have e := (identifyFrames c d f hf he).formula d.cover a i (le_refl T) h
  rw [Framing.resM_id,Framing.resM_id] at e
  change val (c.frame (f i)) _ ((identifyFrames c d f hf he).app d.cover a) = _
  rw [e]
  exact val_vec _ _ _

theorem frameIso_one (i : d.I) {T : Opens X} (h : T ≤ d.U i) :
    val (c.frame (f i)) (h.trans (hf i))
      ((frameIso c d f hf he).hom.val.app (op T) (vec (d.atlas.basis i) h 1)) = 1 :=
  (frameIso_coord c d f hf he i h _).trans (val_vec _ _ _)

end DivisorNeighborhoods.Lecture.Line.Unitary
