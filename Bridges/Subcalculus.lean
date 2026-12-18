module

public import Bridges.Rules
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# The subring of forms used in the integrations by parts

The operators are determined by their local graphs. Their identities
hold by uniqueness in the ambient ring.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Forms
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {R : Type*} [Ring R] {e : R →+* R}

namespace Pair
variable (P : Pair R)

def forms (P : Pair R) : Subring R where
  carrier := {a | ∃ x y z, P.Closed a x y z}
  zero_mem' := ⟨_,_,_,Closed.zero⟩
  one_mem' := ⟨_,_,_,Closed.one⟩
  add_mem' := by
    rintro a b ⟨x,y,z,h⟩ ⟨u,v,w,g⟩
    exact ⟨_,_,_,h.add g⟩
  mul_mem' := by
    rintro a b ⟨x,y,z,h⟩ ⟨u,v,w,g⟩
    exact ⟨_,_,_,h.mul g⟩
  neg_mem' := by
    rintro a ⟨x,y,z,h⟩
    exact ⟨_,_,_,h.neg⟩

theorem derivatives (a : P.forms) :
    ∃ x y z : P.forms, P.Closed a.val x.val y.val z.val := by
  obtain ⟨x,y,z,h⟩ : ∃ x y z, P.Closed a.val x y z := a.property
  have hz : P.Closed z 0 0 0 :=
    ⟨h.mixed,by rw [neg_zero]; exact Step.zero,Step.zero,Step.zero⟩
  have hx : P.Closed x 0 (-z) 0 :=
    ⟨h.first,by rw [neg_zero]; exact Step.zero,by simpa using h.mixed.neg,Step.zero⟩
  have hy : P.Closed y z 0 0 :=
    ⟨h.second,by rw [neg_zero]; exact h.mixed,Step.zero,Step.zero⟩
  exact ⟨⟨x,_,_,_,hx⟩,⟨y,_,_,_,hy⟩,⟨z,_,_,_,hz⟩,h⟩

def parity : P.forms →+* P.forms where
  toFun a := ⟨P.e a.val,by
    obtain ⟨x,y,z,h⟩ := P.derivatives a
    exact ⟨_,_,_,h.parity⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' a b := Subtype.ext (map_add P.e a.val b.val)
  map_mul' a b := Subtype.ext (map_mul P.e a.val b.val)

def first (a : P.forms) := (P.derivatives a).choose
def second (a : P.forms) := (P.derivatives a).choose_spec.choose
def mixed (a : P.forms) := (P.derivatives a).choose_spec.choose_spec.choose

theorem spec (a : P.forms) :
    P.Closed a.val (P.first a).val (P.second a).val (P.mixed a).val :=
  (P.derivatives a).choose_spec.choose_spec.choose_spec

theorem first_eq {a b : P.forms} (h : P.d.graph a.val b.val) : P.first a = b :=
  Subtype.ext (P.d.unique (P.spec a).main.dx h)

theorem second_eq {a b : P.forms} (h : P.c.graph a.val b.val) : P.second a = b :=
  Subtype.ext (P.c.unique (P.spec a).main.cy h)

def calculus : Calculus P.forms where
  parity := P.parity
  d := {
    toFun := P.first
    map_zero' := P.first_eq P.d.zero
    map_add' := fun a b => P.first_eq (P.d.add (P.spec a).main.dx (P.spec b).main.dx) }
  dc := {
    toFun := P.second
    map_zero' := P.second_eq P.c.zero
    map_add' := fun a b => P.second_eq (P.c.add (P.spec a).main.cy (P.spec b).main.cy) }
  d_mul a b := P.first_eq (P.d.mul (P.spec a).main.dx (P.spec b).main.dx)
  dc_mul a b := P.second_eq (P.c.mul (P.spec a).main.cy (P.spec b).main.cy)
  d_sq a := P.first_eq (P.spec a).first.dx
  dc_sq a := P.second_eq (P.spec a).second.cy
  anti a := by
    change P.second (P.first a) = -P.first (P.second a)
    have h : P.first (P.second a) = P.mixed a := P.first_eq (P.spec a).second.dx
    rw [h]; exact P.second_eq (P.spec a).first.cy
  dc_odd a := by
    change P.parity (P.second a) = -P.second (P.parity a)
    have h : P.second (P.parity a) = -P.parity (P.second a) :=
      P.second_eq (P.spec a).main.ey'
    rw [h,neg_neg]

theorem d_spec (a : P.forms) : P.d.graph a.val (P.calculus.d a).val := (P.spec a).main.dx
theorem c_spec (a : P.forms) : P.c.graph a.val (P.calculus.dc a).val := (P.spec a).main.cy

theorem read_d {a : P.forms} {x : R} (h : P.d.graph a.val x) : (P.calculus.d a).val = x :=
  P.d.unique (P.d_spec a) h

theorem read_c {a : P.forms} {x : R} (h : P.c.graph a.val x) : (P.calculus.dc a).val = x :=
  P.c.unique (P.c_spec a) h

end Pair
end DivisorNeighborhoods.Forms
