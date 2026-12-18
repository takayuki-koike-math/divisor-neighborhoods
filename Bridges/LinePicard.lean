module

public import Bridges.LineCoordinates
public import ANNS.ChapterII.RingedDual

/-!
# Comparison of the two invertible sheaves on a common refinement

Čech descent identifies the module of the quotient of transition
functions with the tensor product by the inverse line. We also
obtain the criterion for a global generating section.
-/

@[expose] public section
noncomputable section
open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

namespace DivisorNeighborhoods.Lecture.Line
open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison Descent Descent.Frame
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

variable {X : RingedSpace.{0}} {T D : Opens X}


namespace System
variable (a b c : System X)

def pic : Pic X := lineClass a.sheaf a.invertible

theorem pic_cech : remark_3_104 X a.pic = a.atlas.cech := ofData_cech _

theorem pic_eq : a.pic = b.pic ↔ Nonempty (a.sheaf ≅ b.sheaf) :=
  class_eq_iff _ _

theorem pic_zero : a.pic = 0 ↔ Nonempty (Structure X ≅ a.sheaf) := by
  rw [eq_comm,← unit_class X]
  exact class_eq_iff _ _

variable {a b c}

/-- Quotient transition data on a common refinement. -/
structure Ratio (a b c : System X) where
  left : c.I → a.I
  right : c.I → b.I
  lsub : ∀ i, c.U i ≤ a.U (left i)
  rsub : ∀ i, c.U i ≤ b.U (right i)
  mul : ∀ i j, ∀ {T : Opens X} (hi : T ≤ c.U i) (hj : T ≤ c.U j),
    (c.unit i j hi hj).val *
      (b.unit (right i) (right j) (hi.trans (rsub i)) (hj.trans (rsub j))).val =
    (a.unit (left i) (left j) (hi.trans (lsub i)) (hj.trans (lsub j))).val

namespace Ratio
variable (r : Ratio a b c)

def lref : Refinement a.U c.U := ⟨r.left,r.lsub⟩
def rref : Refinement b.U c.U := ⟨r.right,r.rsub⟩

theorem add :
    c.cochain + pull (units X).obj r.rref 1 b.cochain =
      pull (units X).obj r.lref 1 a.cochain := by
  funext t
  let Z := meet c.U t
  let i := t 0
  let j := t 1
  have hi : Z ≤ c.U i := fun _ hx => hx 0
  have hj : Z ≤ c.U j := fun _ hx => hx 1
  let L : Z ≤ meet a.U (r.left ∘ t) := fun _ hx k => r.lsub (t k) (hx k)
  let R' : Z ≤ meet b.U (r.right ∘ t) := fun _ hx k => r.rsub (t k) (hx k)
  apply (unitSection X Z).injective
  apply Additive.toMul.injective
  apply Units.ext
  have e₁ := a.res (r.left i) (r.left j) (T := meet a.U (r.left ∘ t))
    (fun _ hx => hx 0) (fun _ hx => hx 1) L
  have e₂ := b.res (r.right i) (r.right j) (T := meet b.U (r.right ∘ t))
    (fun _ hx => hx 0) (fun _ hx => hx 1) R'
  exact (congrArg ((c.unit i j hi hj).val * ·) e₂).trans
    ((r.mul i j hi hj).trans e₁.symm)

include r in
theorem cech : c.atlas.cech + b.atlas.cech = a.atlas.cech := by
  change leg (units X).obj 1 c.cover (cl c.cochain c.closed) +
    leg (units X).obj 1 b.cover (cl b.cochain b.closed) =
      leg (units X).obj 1 a.cover (cl a.cochain a.closed)
  rw [← leg_apply (units X) 1 b.cover c.cover r.rref,← leg_apply (units X) 1 a.cover c.cover r.lref,
    cl_pull,cl_pull,← map_add,← cl_add]
  exact congrArg (leg (units X).obj 1 c.cover) (cl_eq_mk _ _ _ _ r.add)

include r in
theorem pic_eq : c.pic = a.pic - b.pic := by
  apply eq_sub_of_add_eq
  apply (remark_3_104 X).injective
  rw [map_add,pic_cech,pic_cech,pic_cech]
  exact r.cech

include r in
theorem tensor_inverse :
    Nonempty (c.sheaf ≅ (Modules.tensor (inverseLine b.invertible)).obj a.sheaf) := by
  apply (class_eq_iff c.invertible (Framing.invertible_tensor a.invertible
    (inverse_invertible b.invertible))).mp
  rw [Framing.remark_3_104_tensor a.invertible (inverse_invertible b.invertible),inverse_class]
  rw [← sub_eq_add_neg]
  exact r.pic_eq

include r in
theorem trivial_iff :
    Nonempty (Structure X ≅ c.sheaf) ↔ Nonempty (a.sheaf ≅ b.sheaf) := by
  rw [← c.pic_zero,← a.pic_eq b,r.pic_eq,sub_eq_zero]

end Ratio

end System
end DivisorNeighborhoods.Lecture.Line
