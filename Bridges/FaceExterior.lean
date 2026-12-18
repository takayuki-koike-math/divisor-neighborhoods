module

public import Bridges.BoundaryZero

/-!
# Outward sign of the boundary density

In a marked chart the differential of u is minus the marked coordinate.
The coefficient of du ∧ η is the outward face coefficient of η.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler.Boundary
open ANNS ANNS.BoxFormStokes Set Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

open Exterior ScalarExteriorProduct
local notation "Box" => ANNS.BoxFormStokes.Model
variable {n : ℕ}

private theorem sign_cancel (n : ℕ) (z : ℂ) :
    ((-1 : ℂ)^n) * (((-1 : ℤ)^n) • z) = z := by
  rw [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,← mul_assoc,← mul_pow,
    neg_mul_neg,one_mul,one_pow,one_mul]

theorem first_part (d : Piece (Box n) 1) (a : Total (Box n)) :
    part (n+1) (put d * a) (frame n) =
      ∑ i, ((-1 : ℤ)^i.val) • (oneToLinear d (frame n i) * part n a (i.removeNth (frame n))) := by
  let : Ring (Total (Box n)) := inferInstance
  induction a using total_induction with
  | h₀ => simp
  | h₂ a b ha hb =>
    rw [mul_add,map_add,ContinuousAlternatingMap.add_apply,ha,hb,map_add]
    simp only [ContinuousAlternatingMap.add_apply,mul_add,smul_add,Finset.sum_add_distrib]
  | @h₁ p a =>
    rw [swap,one_mul,put_mul,map_smul,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
    by_cases he : p = n
    · subst p
      rw [part_put,part_put,wedge_one_apply,sign_cancel]
    · rw [part_other (by omega : p+1 ≠ n+1),part_other he]
      simp

theorem outward (i : Fin (n+1)) (d : Piece (Box n) 1) (a : Total (Box n))
    (h : ∀ v, oneToLinear d v = -(v i : ℂ)) :
    part (n+1) (put d * a) (frame n) = -faceCoefficient n i (part n a) := by
  rw [first_part,Finset.sum_eq_single i]
  · rw [h]
    change ((-1 : ℤ)^i.val) • (-((frame n i i) : ℂ) * _) =
      -(((-1 : ℤ)^i.val) • (part n a (i.removeNth (frame n))))
    simp [frame]
  · intro j _ hj
    rw [h,frame,Pi.single_eq_of_ne (Ne.symm hj)]
    simp
  · simp

end DivisorNeighborhoods.Kahler.Boundary
