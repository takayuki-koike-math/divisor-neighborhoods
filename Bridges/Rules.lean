module

public import DivisorNeighborhoods.Forms
public import Mathlib.Tactic.NoncommRing

/-!
# A calculus from the graphs of two local differentials

Start with two partially defined derivations. Work inside the subring of
forms whose two derivatives and mixed derivative exist with the required
relations. We prove closure under sums, products and both derivatives.
Thus it suffices to check the differential identities on the functions
and on the background form used in the proof.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Forms
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {R : Type*} [Ring R] {e : R →+* R}

/-- The graph of a partially defined graded derivation. -/
structure Rule (e : R →+* R) where
  graph : R → R → Prop
  unique : ∀ {a x y}, graph a x → graph a y → x = y
  zero : graph 0 0
  one : graph 1 0
  add : ∀ {a b x y}, graph a x → graph b y → graph (a+b) (x+y)
  neg : ∀ {a x}, graph a x → graph (-a) (-x)
  mul : ∀ {a b x y}, graph a x → graph b y → graph (a*b) (x*b + e a*y)

structure Pair (R : Type*) [Ring R] where
  e : R →+* R
  invol : ∀ a, e (e a) = a
  d : Rule e
  c : Rule e

namespace Pair
variable {P : Pair R} {a b x y z u v w : R}

/-- Derivatives of a form and its parity transform. -/
structure Step (P : Pair R) (a x y : R) : Prop where
  dx : P.d.graph a x
  cy : P.c.graph a y
  ex' : P.d.graph (P.e a) (-P.e x)
  ey' : P.c.graph (P.e a) (-P.e y)

namespace Step

theorem even (he : P.e a = a) (hx : P.e x = -x) (hy : P.e y = -y)
    (hd : P.d.graph a x) (hc : P.c.graph a y) : P.Step a x y :=
  ⟨hd,hc,by rwa [he,hx,neg_neg],by rwa [he,hy,neg_neg]⟩

theorem odd (he : P.e a = -a) (hx : P.e x = x) (hy : P.e y = y)
    (hd : P.d.graph a x) (hc : P.c.graph a y) : P.Step a x y :=
  ⟨hd,hc,by rw [he,hx]; exact P.d.neg hd,by rw [he,hy]; exact P.c.neg hc⟩

theorem zero : P.Step 0 0 0 := even (map_zero _) (by simp) (by simp) P.d.zero P.c.zero
theorem one : P.Step 1 0 0 := even (map_one _) (by simp) (by simp) P.d.one P.c.one

theorem add (h : P.Step a x y) (g : P.Step b u v) : P.Step (a+b) (x+u) (y+v) := by
  refine ⟨P.d.add h.dx g.dx,P.c.add h.cy g.cy,?_,?_⟩
  · simpa only [map_add,neg_add] using P.d.add h.ex' g.ex'
  · simpa only [map_add,neg_add] using P.c.add h.ey' g.ey'

theorem neg (h : P.Step a x y) : P.Step (-a) (-x) (-y) := by
  refine ⟨P.d.neg h.dx,P.c.neg h.cy,?_,?_⟩
  · simpa only [map_neg] using P.d.neg h.ex'
  · simpa only [map_neg] using P.c.neg h.ey'

theorem parity (h : P.Step a x y) : P.Step (P.e a) (-P.e x) (-P.e y) := by
  refine ⟨h.ex',h.ey',?_,?_⟩
  · simpa only [map_neg,P.invol,neg_neg] using h.dx
  · simpa only [map_neg,P.invol,neg_neg] using h.cy

theorem mul (h : P.Step a x y) (g : P.Step b u v) :
    P.Step (a*b) (x*b + P.e a*u) (y*b + P.e a*v) := by
  refine ⟨P.d.mul h.dx g.dx,P.c.mul h.cy g.cy,?_,?_⟩
  · simpa only [map_mul,map_add,neg_add,neg_mul,mul_neg] using P.d.mul h.ex' g.ex'
  · simpa only [map_mul,map_add,neg_add,neg_mul,mul_neg] using P.c.mul h.ey' g.ey'

end Step

structure Closed (P : Pair R) (a x y z : R) : Prop where
  main : P.Step a x y
  first : P.Step x 0 (-z)
  second : P.Step y z 0
  mixed : P.Step z 0 0

namespace Closed
theorem zero : P.Closed 0 0 0 0 :=
  ⟨Step.zero,by rw [neg_zero]; exact Step.zero,Step.zero,Step.zero⟩

theorem one : P.Closed 1 0 0 0 :=
  ⟨Step.one,by rw [neg_zero]; exact Step.zero,Step.zero,Step.zero⟩

theorem add (h : P.Closed a x y z) (g : P.Closed b u v w) :
    P.Closed (a+b) (x+u) (y+v) (z+w) :=
  ⟨h.main.add g.main,by simpa only [neg_add,zero_add] using h.first.add g.first,
    by simpa using h.second.add g.second,by simpa using h.mixed.add g.mixed⟩

theorem neg (h : P.Closed a x y z) : P.Closed (-a) (-x) (-y) (-z) :=
  ⟨h.main.neg,by simpa using h.first.neg,by simpa using h.second.neg,by simpa using h.mixed.neg⟩

theorem parity (h : P.Closed a x y z) : P.Closed (P.e a) (-P.e x) (-P.e y) (P.e z) :=
  ⟨h.main.parity,by simpa using h.first.parity.neg,by simpa using h.second.parity.neg,
    by simpa using h.mixed.parity⟩

theorem mul (h : P.Closed a x y z) (g : P.Closed b u v w) :
    P.Closed (a*b) (x*b + P.e a*u) (y*b + P.e a*v)
      (z*b + P.e y*u + (-P.e x*v + a*w)) := by
  refine ⟨h.main.mul g.main,?_,?_,?_⟩
  · have hh := (h.first.mul g.main).add (h.main.parity.mul g.first)
    rw [P.invol] at hh
    convert hh using 1 <;> noncomm_ring
  · have hh := (h.second.mul g.main).add (h.main.parity.mul g.second)
    rw [P.invol] at hh
    convert hh using 1; noncomm_ring
  · have hh := ((h.mixed.mul g.main).add (h.second.parity.mul g.first)).add
      ((h.first.parity.neg.mul g.second).add (h.main.mul g.mixed))
    simp only [P.invol,map_neg,map_zero] at hh
    convert hh using 1 <;> noncomm_ring

end Closed
end Pair
end DivisorNeighborhoods.Forms
