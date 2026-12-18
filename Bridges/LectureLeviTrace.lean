module

public import Bridges.LectureMatrix
public import Bridges.LectureSquareIntegral

/-!
# The Wirtinger matrix in the coefficients of §4

Here the matrix of the form ddᶜf is the matrix of mixed Wirtinger
derivatives divided by 2π. The metric is represented by A as in ANNS (95).
We keep the factorial multiplying the undivided power of the metric.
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

open ComplexGeometry
open scoped Manifold ContDiff

variable {n : ℕ} {A : Mat n} {z : H n} {f g : H n → ℝ}

theorem matrix11_mul (c : ℂ) (v : Alg n) : matrix11 (c • v) = c • matrix11 v := by
  ext i j
  simp only [matrix11, map_smul, Finsupp.smul_apply, Matrix.smul_apply, smul_eq_mul,
    mul_div_assoc]

theorem levi_matrix (f : H n → ℝ) (z : H n) :
    matrix11 (complexLevi f z) =
      (2 * (Real.pi : ℂ))⁻¹ • Levi.hessian (Hypersurface.lift f) z := by
  rw [complexLevi, matrix11_mul, matrix11_form]

theorem levi_matrix_rank (f : H n → ℝ) (z : H n) :
    (matrix11 (complexLevi f z)).rank = (Levi.hessian (Hypersurface.lift f) z).rank := by
  rw [levi_matrix, ← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_mul, ← Complex.ofReal_inv]
  exact Hypersurface.rank_scale _ (by positivity)

/-- Raise one index of the normalized mixed Wirtinger matrix. -/
def leviEnd (A : Mat n) (f : H n → ℝ) (z : H n) : Mat n :=
  (2 * (Real.pi : ℂ))⁻¹ • (A⁻¹ * Levi.hessian (Hypersurface.lift f) z)

theorem relative_levi (A : Mat n) (f : H n → ℝ) (z : H n) :
    relativeMatrix A (complexLevi f z) = leviEnd A f z := by
  rw [relativeMatrix, levi_matrix, Matrix.mul_smul, leviEnd]

def traceProduct (P Q : Mat n) : ℂ := P.trace * Q.trace - (P * Q).trace

theorem levi_trace (hn : 1 ≤ n) (ha : A.PosDef) (f : H n → ℝ) (z : H n) :
    complexLevi f z * ppForm singleRow A ^ (n-1) =
      (((n-1).factorial : ℂ) * (leviEnd A f z).trace) • riemannianVolume A := by
  have e := Pencil.trace A (relativeMatrix A (complexLevi f z)) hn
  rw [form_relative ha (ofType_iff.mpr (complexLevi_mem f z)), relative_levi,
    ← riemannianVolume_eq ha] at e
  exact e

theorem levi_mixed (hn : 2 ≤ n) (ha : A.PosDef) (f g : H n → ℝ) (z : H n) :
    complexLevi g z * complexLevi f z * ppForm singleRow A ^ (n-2) =
      (((n-2).factorial : ℂ) * traceProduct (leviEnd A g z) (leviEnd A f z)) •
        riemannianVolume A := by
  have e := Pencil.mixed A (relativeMatrix A (complexLevi g z))
    (relativeMatrix A (complexLevi f z)) hn
  rw [form_relative ha (ofType_iff.mpr (complexLevi_mem g z)),
    form_relative ha (ofType_iff.mpr (complexLevi_mem f z)), relative_levi, relative_levi,
    ← riemannianVolume_eq ha, Matrix.trace_mul_comm] at e
  exact e

/-- The coefficient of (ddᶜf)² ∧ ωⁿ⁻² relative to ωⁿ/n!. -/
def leviSquare (A : Mat n) (f : H n → ℝ) (z : H n) : ℂ :=
  ((n-2).factorial : ℂ) * ((leviEnd A f z).trace ^ 2 - ((leviEnd A f z) ^ 2).trace)

theorem levi_square (hn : 2 ≤ n) (ha : A.PosDef) (f : H n → ℝ) (z : H n) :
    complexLevi f z ^ 2 * ppForm singleRow A ^ (n-2) =
      leviSquare A f z • riemannianVolume A := by
  simpa only [sq, leviSquare, traceProduct] using levi_mixed hn ha f f z

theorem levi_square_eigen (hn : 2 ≤ n) (ha : A.PosDef) (hf : ContDiffAt ℝ 2 f z) :
    leviSquare A f z =
      (((n-2).factorial : ℂ) * (Trace.wedgeCoefficient (eigen ha hf) : ℂ)) :=
  volume_unique ha (levi_square hn ha f z) (square_identity hn ha hf)

theorem levi_square_density (hn : 2 ≤ n) (ha : A.PosDef) (f : H n → ℝ) (z : H n) :
    density n (complexLevi f z ^ 2 * ppForm singleRow A ^ (n-2)) / A.det =
      leviSquare A f z := by
  rw [density_eq ha (levi_square hn ha f z), mul_div_cancel_right₀ _ ha.det_pos.ne']

end DivisorNeighborhoods.Lecture
