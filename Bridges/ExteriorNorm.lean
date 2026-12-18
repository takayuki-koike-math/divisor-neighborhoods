module

public import Bridges.VolumeForm

/-!
# Equation (2.2) for a real (1,1)-form

Compute the trace and the ordinary exterior norm using the real frame
(eᵢ, Jeᵢ). The frame is orthonormal for the metric of ω(b); it need not
diagonalize the form. In degree two the squared exterior norm is one
half of the sum over all ordered pairs of real basis vectors.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Coefficients Complex Matrix
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem tr_square {A : Matrix ι ι ℂ} (ha : A.IsHermitian) :
    (A * A).trace = ∑ i, ((ha.eigenvalues i : ℂ) ^ 2) := by
  let U := ha.eigenvectorUnitary
  let D := diagonal fun i => (ha.eigenvalues i : ℂ)
  have he : A = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U D := ha.spectral_theorem
  conv_lhs => rw [he,← map_mul]
  change ((U : Matrix ι ι ℂ) * (D * D) * star (U : Matrix ι ι ℂ)).trace = _
  rw [Matrix.trace_mul_cycle,show star (U : Matrix ι ι ℂ) * U.val = 1 from U.property.1,one_mul]
  simp only [D,diagonal_mul_diagonal,trace_diagonal,sq]

theorem frobenius_eq {A : Matrix ι ι ℂ} (ha : A.IsHermitian) :
    ∑ i, ∑ j, ‖A i j‖ ^ 2 = ∑ i, ha.eigenvalues i ^ 2 := by
  apply Complex.ofReal_injective
  simp only [ofReal_sum,ofReal_pow]
  rw [← tr_square ha,Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← ha.apply j i,Complex.star_def,mul_conj,← Complex.sq_norm,ofReal_pow]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    (b : E ≃ₗ[ℂ] (ι → ℂ)) {a : Piece E 2}

def contraction (a : Piece E 2) : ℝ := ∑ i, thetaEntry a (axis b i)

def frameBlock (a : Piece E 2) (v w : E) : ℝ :=
  ((a ![v,w]).re ^ 2 + (a ![v,I • w]).re ^ 2 +
    (a ![I • v,w]).re ^ 2 + (a ![I • v,I • w]).re ^ 2) / 2

def twoNormSq (a : Piece E 2) : ℝ :=
  ∑ i, ∑ j, frameBlock a (axis b i) (axis b j)

omit [FiniteDimensional ℝ E] [IsScalarTower ℝ ℂ E] in
theorem frameBlock_eq (ha : Real11 a) (v w : E) :
    frameBlock a v w = ‖Real11.polar a v w‖ ^ 2 := by
  rw [frameBlock,Real11.polar,ha.invariant,← neg_eq_iff_eq_neg.mpr (ha.right_I v w),
    Complex.neg_re,Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,I_mul_re,I_mul_im,
    ha.real,ha.real]
  ring

theorem contraction_eq (ha : Real11 a) :
    contraction b a = ∑ i, ha.values b i := by
  apply Complex.ofReal_injective
  simp only [contraction,ofReal_sum,Real11.values]
  have he : (ha.matrix b).trace = ∑ i, ((ha.herm b).eigenvalues i : ℂ) :=
    (ha.herm b).trace_eq_sum_eigenvalues
  rw [← he,Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => (ha.diagonal b i).symm

omit [FiniteDimensional ℝ E] in
theorem twoNormSq_eq (ha : Real11 a) :
    twoNormSq b a = ∑ i, ha.values b i ^ 2 := by
  rw [twoNormSq,Real11.values,← frobenius_eq (ha.herm b),Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [frameBlock_eq ha]
  simp only [Real11.matrix,ANNS.HermitianSignature.formMatrix,Module.Basis.coe_ofEquivFun]
  rfl

/-- Version 7, equation (2.2). Here Bω includes the divided-power factor. -/
theorem equation_2_2 (hn : 2 ≤ Fintype.card ι) (ha : Real11 a) :
    put a ^ 2 * divided (put (omega b)) (Fintype.card ι - 2) =
      (((contraction b a) ^ 2 - twoNormSq b a : ℝ) : ℂ) • vol b := by
  rw [contraction_eq b ha,twoNormSq_eq b ha,← Trace.wedgeCoefficient_eq,
    divided,sq]
  erw [mul_assoc (put a) (put a) _,mul_smul_comm,mul_smul_comm,square_top b hn ha]
  rw [wFactor,Complex.ofReal_mul,Complex.ofReal_natCast,smul_smul,← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero _),one_mul]

omit [FiniteDimensional ℝ E] in
theorem twoNormSq_nonneg (ha : Real11 a) : 0 ≤ twoNormSq b a := by
  rw [twoNormSq_eq b ha]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem twoNormSq_zero_iff (ha : Real11 a) : twoNormSq b a = 0 ↔ a = 0 := by
  constructor
  · intro hn
    rw [twoNormSq_eq b ha] at hn
    have hz (i : ι) : ha.values b i = 0 := by
      have he := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hn i
        (Finset.mem_univ _)
      exact sq_eq_zero_iff.mp he
    have ht := ha.normal b
    simp only [hz,Complex.ofReal_zero,diagonal_zero,form,Matrix.zero_apply,zero_smul,
      Finset.sum_const_zero] at ht
    exact ht
  · rintro rfl
    simp [twoNormSq,frameBlock]

/-- The trace computed from either unitary coframe depends only on ω. -/
theorem contraction_congr (c : E ≃ₗ[ℂ] (ι → ℂ)) (hw : omega b = omega c)
    (hn : 1 ≤ Fintype.card ι) (ha : Real11 a) :
    contraction b a = contraction c a := by
  have he := trace_top b hn ha
  have hv : vol b = vol c := by rw [vol,vol,hw]
  rw [hw,hv,trace_top c hn ha] at he
  have hh := (sub_smul _ _ (vol c)).trans (sub_eq_zero.mpr he)
  have hq := Complex.ofReal_injective (sub_eq_zero.mp
    ((smul_eq_zero.mp hh).resolve_right (volume_ne c)))
  have hp : zFactor ι ≠ 0 := by unfold zFactor; exact_mod_cast Nat.factorial_ne_zero _
  exact (mul_left_cancel₀ hp hq).symm

theorem twoNormSq_congr (c : E ≃ₗ[ℂ] (ι → ℂ)) (hw : omega b = omega c)
    (hn : 2 ≤ Fintype.card ι) (ha : Real11 a) :
    twoNormSq b a = twoNormSq c a := by
  have he := equation_2_2 b hn ha
  have hv : vol b = vol c := by rw [vol,vol,hw]
  rw [hw,hv,equation_2_2 c hn ha,contraction_congr b c hw (by omega) ha] at he
  have hh := (sub_smul _ _ (vol c)).trans (sub_eq_zero.mpr he)
  have hq := Complex.ofReal_injective (sub_eq_zero.mp
    ((smul_eq_zero.mp hh).resolve_right (volume_ne c)))
  exact (sub_right_injective hq).symm

end DivisorNeighborhoods.Kahler
