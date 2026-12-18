module

public import Bridges.Subcalculus
public import Mathlib.Analysis.Complex.Basic

/-!
# Transport of a graded derivation

Pull a graph back along an injective algebra map which commutes with
parity, allowing a nonzero scalar in the normalization.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Forms
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {R : Type*} [Ring R] {e : R →+* R}

namespace Rule
variable [Algebra ℂ R]

def conjugate (D : Rule e) (j : R →ₐ[ℂ] R) (hi : Function.Injective j)
    (hc : ∀ a, j (e a) = e (j a)) (z : ℂ) (hz : z ≠ 0) : Rule e where
  graph a b := D.graph (j a) (z • j b)
  unique := fun {_ _ _} hx hy => hi (smul_right_injective _ hz (D.unique hx hy))
  zero := by rw [map_zero,smul_zero]; exact D.zero
  one := by rw [map_one,map_zero,smul_zero]; exact D.one
  add := by
    intro a b x y hx hy
    rw [map_add,map_add,smul_add]
    exact D.add hx hy
  neg := by
    intro a x hx
    rw [map_neg,map_neg,smul_neg]
    exact D.neg hx
  mul := by
    intro a b x y hx hy
    rw [map_mul,map_add,map_mul,map_mul,hc,smul_add,← smul_mul_assoc,← mul_smul_comm]
    exact D.mul hx hy

def operators (D : Rule e) (he : Function.Involutive e) (j : R →ₐ[ℂ] R)
    (hi : Function.Injective j) (hc : ∀ a, j (e a) = e (j a)) (z : ℂ) (hz : z ≠ 0) :
    Pair R where
  e := e
  invol := he
  d := D
  c := D.conjugate j hi hc z hz


variable (D : Rule e) (he : Function.Involutive e) (j : R →ₐ[ℂ] R)
    (hi : Function.Injective j) (hc : ∀ a, j (e a) = e (j a)) (z : ℂ) (hz : z ≠ 0)

theorem closed_fixed {a : R} (ha : e a = a) (hj : j a = a) (hd : D.graph a 0) :
    (D.operators he j hi hc z hz).Closed a 0 0 0 := by
  have ht : (D.conjugate j hi hc z hz).graph a 0 := by
    change D.graph (j a) (z • j 0)
    rw [hj,map_zero,smul_zero]
    exact hd
  exact ⟨Pair.Step.even ha (by simp) (by simp) hd ht,
    by rw [neg_zero]; exact Pair.Step.zero,Pair.Step.zero,Pair.Step.zero⟩

theorem closed_generator
    (sm : ∀ {a x}, D.graph a x → ∀ r : ℂ, D.graph (r • a) (r • x))
    {a u v w : R} (da : D.graph a u) (du : D.graph u 0) (dv : D.graph v w) (dw : D.graph w 0)
    (ea : e a = a) (eu : e u = -u) (ev : e v = -v) (ew : e w = w)
    (ja : j a = a) (ju : j u = -z • v) (jv : z • j v = u) (jw : j w = w) :
    (D.operators he j hi hc z hz).Closed a u v w := by
  let P := D.operators he j hi hc z hz
  have hx : P.c.graph a v := by
    change D.graph (j a) (z • j v)
    rw [ja,jv]; exact da
  have hy : P.c.graph u (-w) := by
    change D.graph (j u) (z • j (-w))
    rw [ju,map_neg,jw,smul_neg,← neg_smul]
    exact sm dv (-z)
  have ht : P.c.graph v 0 := by
    change D.graph (j v) (z • j 0)
    have hr : j v = z⁻¹ • u := by rw [← jv,inv_smul_smul₀ hz]
    rw [hr,map_zero,smul_zero]
    simpa using sm du z⁻¹
  exact ⟨Pair.Step.even ea eu ev da hx,Pair.Step.odd eu (map_zero _) (by rw [map_neg]; exact congrArg Neg.neg ew) du hy,
    Pair.Step.odd ev ew (map_zero _) dv ht,(D.closed_fixed he j hi hc z hz ew jw dw).main⟩

end Rule
end DivisorNeighborhoods.Forms
