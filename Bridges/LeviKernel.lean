module

public import Bridges.Tangential

/-!
# Null vectors of semipositive Levi forms

Use the diagonal coordinates supplied by ANNS to pass from a zero
diagonal value to the vanishing of all mixed evaluations.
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

open ANNS.HermitianSignature Exterior Coefficients
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
    (b : E ≃ₗ[ℂ] (ι → ℂ)) {a : Piece E 2} {g : E →L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] in
theorem hermitian_diagonal (ha : Real11 a) (v w : E) :
    ha.hermitian v w =
      diagonalForm (ha.values b) (spectral b (ha.herm b) v) (spectral b (ha.herm b) w) := by
  have he : ha.hermitian v w = matrixForm (ha.matrix b) (b v) (b w) := by
    simpa only [Real11.matrix,Module.Basis.ofEquivFun_repr_apply] using
      form_eq_matrixForm (Module.Basis.ofEquivFun b) ha.hermitian v w
  exact he.trans (matrixForm_eq_diagonal (ha.herm b) _ _)

omit [FiniteDimensional ℝ E] in
theorem quadratic (ha : Real11 a) (v : E) :
    thetaEntry a v = ∑ i, ha.values b i * ‖spectral b (ha.herm b) v i‖ ^ 2 := by
  have he : thetaEntry a v = (ha.hermitian v v).re := by
    change _ = (Real11.polar a v v).re
    rw [Real11.polar,Complex.sub_re,Complex.I_mul_re,ha.real,neg_zero,sub_zero]
    rfl
  rw [he,hermitian_diagonal b ha,diagonalForm,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul,Complex.ofReal_re]

include b in
theorem null_of_diagonal (ha : Real11 a) (hp : ∀ v, 0 ≤ thetaEntry a v)
    {v : E} (hv : thetaEntry a v = 0) : ha.hermitian v = 0 := by
  rw [quadratic b ha] at hv
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (ha.values_nonneg b hp i) (sq_nonneg _))).mp hv
  ext w : 1
  rw [hermitian_diagonal b ha,diagonalForm]
  apply Finset.sum_eq_zero
  intro i hi
  rcases mul_eq_zero.mp (he i hi) with hz | hz
  · rw [hz,Complex.ofReal_zero,zero_mul,zero_mul]
  · rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hz),mul_zero,zero_mul]

omit [FiniteDimensional ℝ E] [IsScalarTower ℝ ℂ E] in
theorem grad_zero (v : E) : gradEntry g v = 0 ↔ ComplexTangent g v := by
  rw [gradEntry,div_eq_zero_iff,or_iff_left (by positivity)]
  constructor
  · intro h
    exact ⟨by nlinarith [sq_nonneg (g (Complex.I • v))],by nlinarith [sq_nonneg (g v)]⟩
  · intro h
    rw [h.1,h.2]
    norm_num

theorem radial_square (g : E →L[ℝ] ℝ) : put (radialForm g) * put (radialForm g) = 0 := by
  have he : put (radialForm g) = put (first g) * put (conjugateDiff g) :=
    (put_mul (first g) (conjugateDiff g)).symm
  have hh {R : Type} [Ring R] (x y : R) (h₁ : y * x = -(x * y)) (h₂ : x * x = 0) :
      x * y * (x * y) = 0 := by
    rw [mul_assoc,← mul_assoc y,h₁,neg_mul,mul_neg,← mul_assoc,← mul_assoc,h₂,
      zero_mul,zero_mul,neg_zero]
  rw [he]
  exact hh (R := Total E) (put (first g)) (put (conjugateDiff g))
    (one_swap (conjugateDiff g) (first g)) (one_sq (first g))

end DivisorNeighborhoods.Kahler.Boundary
