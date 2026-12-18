module

public import Bridges.LectureMinors
public import Bridges.LectureLeviTrace

/-!
# Exterior powers detect rank, without a background form

ANNS supplies the top power and Oka detects rank by minors. Together
with a rank factorization they identify *all* vanishing powers. This
algebraic statement does not require semipositivity. Positivity is needed
when replacing the square by its product with a power of one fixed metric.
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

variable {n k : ℕ} {A : Mat n} {v : Alg n}

theorem above_dimension (A : Mat n) : ppForm singleRow A ^ (n+1) = 0 := by
  have hc : ∀ i j, Commute (omegaRow A i) (omegaRow A j) :=
    fun i j => (((two_commutes .hol _ _ _).mul_right
      (two_commutes .anti _ _ _)).smul_left Complex.I).smul_right Complex.I
  rw [omega_rows]
  exact (power_simple_sum _ hc (fun _ => simple_zero _ _ _)).1

theorem above_rank (A : Mat n) : ppForm singleRow A ^ (A.rank + 1) = 0 := by
  obtain ⟨U,V,h⟩ := RowColumn.factor A
  have e := congrArg (RowColumn.act U V) (above_dimension (1 : Mat A.rank))
  rw [map_pow, RowColumn.form, Matrix.mul_one, h, map_zero] at e
  exact e

theorem powers_detect_rank (A : Mat n) (k : ℕ) :
    ppForm singleRow A ^ k ≠ 0 ↔ k ≤ A.rank := by
  constructor
  · exact fun he => le_of_not_gt fun h => he (pow_eq_zero_of_le h (above_rank A))
  · intro h he
    obtain ⟨u,v,hd⟩ := (Oka.Grauert.LocalRank.rank_by_minors A).mp h
    have e := RowColumn.minor A u v
    rw [he, map_zero, map_zero] at e
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) hd e.symm

/-- Valid even in bidegrees above the dimension and in dimension zero. -/
theorem form_power_iff (hv : ofType 1 1 v) (k : ℕ) :
    v ^ k = 0 ↔ (matrix11 v).rank < k := by
  rw [← not_le, ← powers_detect_rank, recover11 hv, not_ne_iff]

theorem powers_minor (hv : ofType 1 1 v) (u w : Fin k → Fin n) :
    density k (RowColumn.pick u w (divided v k)) = ((matrix11 v).submatrix u w).det := by
  have e := RowColumn.minor (matrix11 v) u w
  rw [recover11 hv] at e
  rw [divided, map_smul, map_smul, e, smul_eq_mul, inv_mul_cancel_left₀
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

theorem levi_power_iff (f : H n → ℝ) (z : H n) (k : ℕ) :
    complexLevi f z ^ k = 0 ↔ (Levi.hessian (Hypersurface.lift f) z).rank < k := by
  rw [form_power_iff (ofType_iff.mpr (complexLevi_mem f z)), levi_matrix_rank]

/-- Semipositivity rules out cancellation in the trace test at degree two. -/
theorem square_test_iff (hn : 2 ≤ n) (ha : A.PosDef) {f : H n → ℝ} {z : H n}
    (hf : ContDiffAt ℝ 2 f z) (hp : (Levi.hessian (Hypersurface.lift f) z).PosSemidef) :
    complexLevi f z ^ 2 * ppForm singleRow A ^ (n-2) = 0 ↔ complexLevi f z ^ 2 = 0 := by
  rw [square_zero_iff hn ha hf hp, levi_power_iff]
  exact Nat.lt_succ_iff.symm

variable {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]

theorem ddcu_power_iff (u : X → ℝ) (x : X) (k : ℕ) :
    ddcu n u x ^ k = 0 ↔ (complexHessian n u x).rank < k :=
  levi_power_iff _ _ k

theorem ddcu_nonzero_iff (u : X → ℝ) (x : X) (k : ℕ) :
    ddcu n u x ^ k ≠ 0 ↔ k ≤ (complexHessian n u x).rank :=
  (not_congr (ddcu_power_iff u x k)).trans not_lt

end DivisorNeighborhoods.Lecture
