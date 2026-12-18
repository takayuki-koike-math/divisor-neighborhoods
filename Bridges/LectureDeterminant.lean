module

public import Bridges.LecturePencil

/-!
# ANNS III.1.25 and the coefficients of mixed exterior powers

Compare the coefficients of the pencil A(1 + zB) in the identity
for the n-th power of (95). The first variation twice, *including* the
variation of AB, yields the correction term tr(CB). Nothing in this
calculation presupposes that the matrices are Hermitian or invertible.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent Bidegree OneOne
open Exterior Kahler
open scoped Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

namespace Pencil
open Polynomial

variable {n : ℕ} (A B : Mat n)

/-- A scalar polynomial identity, obtained from the exterior algebra
identity for each value of the parameter. -/
theorem test_omega (L : Module.Dual ℂ (Alg n)) :
    test L (ppForm singleRow A) (ppForm singleRow (A * B)) n =
      C ((n.factorial : ℂ) * L (A.det • volume n)) * detTest B := by
  apply Polynomial.funext
  intro z
  rw [test_eval L (commute _ _), ← form_add_smul, omega_power, det_factor,
    map_nsmul, nsmul_eq_mul, map_smul, smul_eq_mul, eval_mul, eval_C, map_smul, smul_eq_mul]
  ring

/-- All the coefficients of a single pencil. This includes singular A. -/
theorem powers {k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℂ) •
        (ppForm singleRow (A * B) ^ k * ppForm singleRow A ^ (n-k)) =
      ((n.factorial : ℂ) * (detTest B).coeff k) • (A.det • volume n) := by
  apply Pencil.ext
  intro L
  rw [map_smul, smul_eq_mul, ← test_coeff L _ _ hk, test_omega, coeff_C_mul]
  simp only [map_smul, smul_eq_mul]
  ring

/-- The trace insertion. -/
theorem trace (hn : 1 ≤ n) :
    ppForm singleRow (A * B) * ppForm singleRow A ^ (n-1) =
      (((n-1).factorial : ℂ) * B.trace) • (A.det • volume n) := by
  have e := powers A B hn
  have hz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.choose_one_right, pow_one, det_one,
    ← Nat.mul_factorial_pred (show n ≠ 0 by omega), Nat.cast_mul, mul_assoc, mul_smul] at e
  exact (smul_right_injective _ hz) e

/-- Vary the base of the trace calculation while keeping the multiplier B
fixed. The second summand on the left records the variation of AB itself. -/
theorem test_mixed (D : Mat n) (hn : 1 ≤ n) (L : Module.Dual ℂ (Alg n)) :
    let T (M : Mat n) := L.comp (LinearMap.mulLeft ℂ (ppForm singleRow M))
    let ω := ppForm singleRow A
    let δ := ppForm singleRow (A * D)
    test (T (A * B)) ω δ (n-1) + X * test (T (A * (D * B))) ω δ (n-1) =
      C (((n-1).factorial : ℂ) * B.trace * L (A.det • volume n)) * detTest D := by
  intro T ω δ
  apply Polynomial.funext
  intro z
  have e := congrArg L (trace (A + z • (A * D)) B hn)
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, form_add_smul, add_mul,
    smul_mul_assoc, map_add, det_factor] at e
  unfold ω δ
  rw [eval_add, eval_mul, eval_X, test_eval _ (commute _ _), test_eval _ (commute _ _),
    eval_mul, eval_C, ← form_add_smul]
  simp only [map_smul, smul_eq_mul, T, LinearMap.comp_apply, LinearMap.mulLeft_apply] at e ⊢
  exact e.trans (by ring)

/-- Mixed top exterior power. The correction term contains a matrix product,
so using the product of two independent lists of eigenvalues would be wrong. -/
theorem mixed (D : Mat n) (hn : 2 ≤ n) :
    ppForm singleRow (A * B) * ppForm singleRow (A * D) * ppForm singleRow A ^ (n-2) =
      (((n-2).factorial : ℂ) * (B.trace * D.trace - (D * B).trace)) • (A.det • volume n) := by
  have hn' : 1 ≤ n := by omega
  have hm : 1 ≤ n-1 := by omega
  have hz : ((n-1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply Pencil.ext
  intro L
  have e := congrArg (fun p : ℂ[X] => p.coeff 1) (test_mixed A B D hn' L)
  dsimp only at e
  rw [coeff_add, coeff_X_mul _ 0, test_one _ _ _ hm, test_zero _ (commute _ _),
    coeff_C_mul, det_one, show n-1-1 = n-2 by omega] at e
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at e
  rw [← mul_assoc, trace A (D * B) hn', ← Nat.mul_factorial_pred
    (show n-1 ≠ 0 by omega), Nat.cast_mul, show n-1-1 = n-2 by omega] at e
  simp only [map_smul, smul_eq_mul] at e ⊢
  apply mul_left_cancel₀ hz
  linear_combination e

end Pencil
end DivisorNeighborhoods.Lecture
