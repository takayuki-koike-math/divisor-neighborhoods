module

public import Bridges.LectureIdentity
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Coefficients of powers of an affine pencil in the ANNS exterior algebra

Testing on the algebraic dual reduces the identity to *scalar* polynomials.
Only powers of commuting forms are expanded. No diagonalization, choice of
top-degree coordinates, positivity or auxiliary norm on the algebra is needed.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture.Pencil
open ANNS.ChapterIII ComplexTangent Bidegree OneOne
open Polynomial
open scoped Matrix
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

variable {n : ℕ} {A B : Mat n} {a b : Alg n}

/-- The map sending a matrix to the form (95) is complex linear. -/
theorem form_add_smul (A B : Mat n) (z : ℂ) :
    ppForm singleRow (A + z • B) =
      ppForm singleRow A + z • ppForm singleRow B := by
  simp only [ppForm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

theorem commute (A B : Mat n) :
    Commute (ppForm singleRow A) (ppForm singleRow B) := by
  rw [omega_rows, omega_rows]
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  exact (((two_commutes .hol _ _ _).mul_right
    (two_commutes .anti _ _ _)).smul_left Complex.I).smul_right Complex.I

/-- The polynomial obtained by testing `(a + z • b)^m` against `L`. -/
def test (L : Module.Dual ℂ (Alg n)) (a b : Alg n) (m : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (m+1),
    C ((m.choose k : ℂ) * L (b ^ k * a ^ (m-k))) * X ^ k

theorem test_eval (L : Module.Dual ℂ (Alg n)) (h : Commute a b) (m : ℕ) (z : ℂ) :
    eval z (test L a b m) = L ((a + z • b) ^ m) := by
  rw [add_comm a, (h.symm.smul_left z).add_pow, map_sum, test, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_pow, eval_X, eval_C, ← nsmul_eq_mul', map_nsmul,
    _root_.smul_pow, smul_mul_assoc, map_smul, smul_eq_mul, nsmul_eq_mul]
  ring

theorem test_zero (L : Module.Dual ℂ (Alg n)) (h : Commute a b) (m : ℕ) :
    (test L a b m).coeff 0 = L (a ^ m) := by
  rw [coeff_zero_eq_eval_zero, test_eval L h, zero_smul, add_zero]

theorem test_coeff (L : Module.Dual ℂ (Alg n)) (a b : Alg n)
    {m k : ℕ} (hk : k ≤ m) :
    (test L a b m).coeff k = (m.choose k : ℂ) * L (b ^ k * a ^ (m-k)) := by
  rw [test, finsetSum_coeff, Finset.sum_eq_single_of_mem k
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
  · exact (coeff_C_mul_X_pow _ _ _).trans (ite_eq_left rfl)
  · intro i _ hi
    rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hi)]

theorem test_one (L : Module.Dual ℂ (Alg n)) (a b : Alg n) {m : ℕ} (hm : 1 ≤ m) :
    (test L a b m).coeff 1 = (m : ℂ) * L (b * a ^ (m-1)) := by
  rw [test_coeff L a b hm, pow_one, Nat.choose_one_right]

/-- The determinant test, with the variable acting on the right. -/
def detTest (B : Mat n) : ℂ[X] :=
  Matrix.det (1 + (X : ℂ[X]) • B.map C)

theorem det_eval (B : Mat n) (z : ℂ) :
    eval z (detTest B) = (1 + z • B).det := by
  change evalRingHom z (Matrix.det _) = _
  rw [RingHom.map_det, map_add, map_one]
  congr 2
  ext i j
  simp [Matrix.smul_apply, RingHom.mapMatrix_apply]
  exact mul_comm _ _

theorem det_one (B : Mat n) : (detTest B).coeff 1 = B.trace :=
  Matrix.coeff_det_one_add_X_smul_one B

theorem det_factor (A B : Mat n) (z : ℂ) :
    (A + z • (A * B)).det = A.det * eval z (detTest B) := by
  rw [det_eval, ← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]

theorem ext {v w : Alg n} (h : ∀ L : Module.Dual ℂ (Alg n), L v = L w) : v = w := by
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro L
  rw [map_sub, h L, sub_self]

end DivisorNeighborhoods.Lecture.Pencil
