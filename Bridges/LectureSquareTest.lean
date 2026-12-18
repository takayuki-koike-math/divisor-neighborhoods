module

public import Bridges.LecturePower

/-!
# Tests of the square coefficient and of the semipositivity assumption

In complex dimension two there is no metric factor in the square test.
In dimension three a real form of full rank can have a zero top coefficient
if it is indefinite. All computations use the same exterior algebra and
matrix formulas as in the proof.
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

namespace SquareTest

theorem surface (A : Mat 2) (v : Alg 2) (hv : ofType 1 1 v) :
    v ^ 2 * ppForm singleRow A ^ (2-2 : ℕ) = 0 ↔ (matrix11 v).rank ≤ 1 := by
  rw [Nat.sub_self, pow_zero, mul_one, form_power_iff hv]
  exact Nat.lt_succ_iff

/-- The indefinite matrix diag(1,1,−1/2) in the Euclidean metric. -/
def indefinite : Mat 3 := Matrix.diagonal ![1,1,-(1:ℂ)/2]

theorem indefinite_hermitian : indefinite.IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  ext i
  fin_cases i <;> simp [Pi.star_apply]

theorem determinant : indefinite.det = -(1:ℂ)/2 := by
  rw [indefinite,Matrix.det_diagonal,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp

theorem traces : indefinite.trace * indefinite.trace - (indefinite * indefinite).trace = 0 := by
  rw [indefinite, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Matrix.trace_diagonal]
  simp [Fin.sum_univ_succ]
  norm_num

theorem zero_top :
    ppForm singleRow indefinite ^ 2 * ppForm singleRow (1 : Mat 3) = 0 := by
  have h := Pencil.mixed (1 : Mat 3) indefinite indefinite (by decide)
  simpa only [one_mul, show 3-2 = 1 by decide, pow_one, traces, mul_zero, zero_smul,
    sq] using h

theorem nonzero_square : ppForm singleRow indefinite ^ 2 ≠ 0 := by
  have h : indefinite.det ≠ 0 := by rw [determinant]; norm_num
  rw [powers_detect_rank, Matrix.rank_of_det_ne_zero h, Fintype.card_fin]
  decide

/-- Reality alone cannot justify the implication in Lemma 4.2. -/
theorem cancellation :
    ∃ v : Alg 3, ofType 1 1 v ∧ barAlg 3 v = v ∧
      v ^ 2 * ppForm singleRow (1 : Mat 3) = 0 ∧ v ^ 2 ≠ 0 := by
  refine ⟨ppForm singleRow indefinite,ofType_iff.mpr (matrix_mem _),
    (by rw [formula_95_real]; exact indefinite_hermitian),zero_top,nonzero_square⟩

end SquareTest
end DivisorNeighborhoods.Lecture
