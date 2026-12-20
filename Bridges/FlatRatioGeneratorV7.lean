module

public import Bridges.LineClass

/-!
# The generator of the comparison line on the reduced support in v7

Transport the frames of the flat line along the specified isomorphism.
Their coordinates in the divisor frames glue on the common refinement.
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

variable {X : RingedSpace.{0}} {a b c : System X}
    (r : System.Ratio a b c) (e : b.sheaf ≅ a.sheaf)

def generatorCoefficient (i : c.I) : R X (c.U i) :=
  coeff (a.atlas.basis (r.left i)) ((b.atlas.framed.transport e.symm).frame (r.right i))
    (r.lsub i) (r.rsub i)

private theorem generatorCoefficient_res (i : c.I) {T : Opens X} (h : T ≤ c.U i) :
    resR h (generatorCoefficient r e i) =
      coeff (a.atlas.basis (r.left i)) ((b.atlas.framed.transport e.symm).frame (r.right i))
        (h.trans (r.lsub i)) (h.trans (r.rsub i)) := by
  unfold generatorCoefficient coeff
  rw [← val_res, ← vec_res, map_one]

theorem generatorCoefficient_compatible : c.Compatible (generatorCoefficient r e) := by
  intro i j T hi hj
  let A := fun k => a.atlas.basis (r.left k)
  let B := fun k => (b.atlas.framed.transport e.symm).frame (r.right k)
  let il := hi.trans (r.lsub i)
  let ir := hi.trans (r.rsub i)
  let jl := hj.trans (r.lsub j)
  let jr := hj.trans (r.rsub j)
  have ha : coeff (A i) (A j) il jl = (a.unit (r.left i) (r.left j) il jl).val :=
    (a.atlas.coeff_g _ _ il jl).trans (a.transition _ _ il jl)
  have hb : coeff (B i) (B j) ir jr = (b.unit (r.right i) (r.right j) ir jr).val :=
    (b.atlas.framed.transport_coeff e.symm (r.right i) (r.right j) ir jr).trans
      ((b.atlas.coeff_g _ _ ir jr).trans (b.transition _ _ ir jr))
  rw [generatorCoefficient_res, generatorCoefficient_res]
  apply (b.unit (r.right i) (r.right j) ir jr).isUnit.mul_left_inj.mp
  calc
    _ = coeff (A i) (B j) il jr := by rw [← hb, coeff_mul]
    _ = coeff (A i) (A j) il jl * coeff (A j) (B j) jl jr := (coeff_mul _ _ _ _ _ _).symm
    _ = _ := by rw [ha, ← r.mul i j hi hj, mul_right_comm]

/-- The generating section corresponding to the chosen isomorphism of lines. -/
def generator : H0 c.sheaf :=
  c.assemble (generatorCoefficient r e) (generatorCoefficient_compatible r e)

theorem generator_coord (i : c.I) :
    c.coord (generator r e) i = val (a.atlas.basis (r.left i)) (r.lsub i)
      (e.hom.val.app (op (c.U i)) (vec (b.atlas.basis (r.right i)) (r.rsub i) 1)) :=
  c.coord_assemble (generatorCoefficient r e) (generatorCoefficient_compatible r e) i

theorem generator_generates : Generates (generator r e) := by
  apply (c.generates _).mpr
  intro i
  rw [generator_coord]
  exact (Frame.trans (a.atlas.basis (r.left i))
    ((b.atlas.framed.transport e.symm).frame (r.right i)) (r.lsub i) (r.rsub i)).isUnit

theorem generator_unique (z : H0 c.sheaf)
    (hz : ∀ i, c.coord z i = val (a.atlas.basis (r.left i)) (r.lsub i)
      (e.hom.val.app (op (c.U i)) (vec (b.atlas.basis (r.right i)) (r.rsub i) 1))) :
    z = generator r e :=
  c.coord_ext (fun i => (hz i).trans (generator_coord r e i).symm)

end DivisorNeighborhoods.Lecture.Line.Unitary
