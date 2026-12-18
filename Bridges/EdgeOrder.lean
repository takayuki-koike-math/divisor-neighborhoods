module

public import Bridges.LecturePicard

/-!
# The order afforded by retaining the band volume

The endpoint estimate permits μ to equal b+1. Here we only compare
the two sufficient orders. Neither is a claim of optimality.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven

def endpointExponent (b : ℝ) : ℕ := ⌈b + 1⌉₊

theorem endpoint_ge (b : ℝ) : b + 1 ≤ (endpointExponent b : ℝ) :=
  Nat.le_ceil _

theorem endpoint_min {b : ℝ} {μ : ℕ} (h : b + 1 ≤ (μ : ℝ)) :
    endpointExponent b ≤ μ := Nat.ceil_le.mpr h

theorem endpoint_le (b : ℝ) : endpointExponent b ≤ exponent b :=
  endpoint_min (exponent_gt b).le

theorem endpoint_integer (m : ℕ) : endpointExponent m = m + 1 := by
  unfold endpointExponent
  exact_mod_cast Nat.ceil_natCast (R := ℝ) (m+1)

theorem endpoint_noninteger {b : ℝ} (h : (⌊b⌋₊ : ℝ) < b) :
    endpointExponent b = exponent b := by
  refine le_antisymm (endpoint_le b) ?_
  unfold exponent
  apply Nat.succ_le_of_lt
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  linarith [endpoint_ge b]

theorem order_positive_endpoint {m : ℕ} (hm : 0 < m) {b : ℝ} (hb : 0 < b) :
    1 ≤ Ideals.orderFor m (endpointExponent b) := by
  have h : 1 < (endpointExponent b : ℝ) := by linarith [endpoint_ge b]
  have h' : 1 < endpointExponent b := by exact_mod_cast h
  have he := Nat.le_mul_of_pos_left (2 * endpointExponent b + 1) hm
  unfold Ideals.orderFor
  omega

theorem endpoint_order_le (m : ℕ) (b : ℝ) :
    Ideals.orderFor m (endpointExponent b) ≤ Ideals.orderFor m (exponent b) := by
  unfold Ideals.orderFor
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (endpoint_le b)) _)) _

/-- For integral b the sufficient order drops by exactly 2m. -/
theorem endpoint_order_saving {m : ℕ} (hm : 0 < m) (b : ℕ) :
    Ideals.orderFor m (exponent b) =
      Ideals.orderFor m (endpointExponent b) + 2*m := by
  unfold Ideals.orderFor exponent
  rw [Nat.floor_natCast,endpoint_integer,
    show 2*(b+2)+1 = 2*(b+1)+1+2 by omega,mul_add m _ 2,mul_comm m 2]
  have hp : 0 < m * (2*(b+1)+1) := by positivity
  omega

end DivisorNeighborhoods.VersionSeven
