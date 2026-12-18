module

public import Bridges.Type11
public import Bridges.UnitAxes

/-!
# Unitary coordinates from a positive real (1,1)-form

A chart only supplies the Kähler form itself. Its Hermitian matrix is
diagonalized by ANNS and its positive eigenvalues are absorbed in the
coframe. There is no continuous choice of eigenvectors in the definition.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Coefficients Matrix Complex ANNS.HermitianSignature Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
    (b : E ≃ₗ[ℂ] (ι → ℂ))

structure Positive (a : Piece E 2) : Prop extends Real11 a where
  pos : ∀ v, v ≠ 0 → 0 < thetaEntry a v

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype ι] in
theorem axis_ne (i : ι) : axis b i ≠ 0 := by
  intro h
  have he := axis_apply b i
  rw [h,map_zero] at he
  have := congrFun he i
  simp at this

namespace Positive

variable {a : Piece E 2} (h : Positive a)

theorem values_pos (h : Positive a) (i : ι) : 0 < h.toReal11.values b i := by
  rw [← h.toReal11.eigen_line b i]
  exact h.pos _ (axis_ne _ _)

/-- The diagonal rescaling by the square roots of the eigenvalues. -/
def rescale (f : ι → ℝ) (hf : ∀ i, 0 < f i) : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) where
  toFun x i := (Real.sqrt (f i) : ℂ) * x i
  invFun x i := (Real.sqrt (f i) : ℂ)⁻¹ * x i
  left_inv x := by
    funext i
    exact inv_mul_cancel_left₀ (by exact_mod_cast (Real.sqrt_pos.mpr (hf i)).ne') _
  right_inv x := by
    funext i
    exact mul_inv_cancel_left₀ (by exact_mod_cast (Real.sqrt_pos.mpr (hf i)).ne') _
  map_add' x y := by funext i; exact mul_add _ _ _
  map_smul' z x := by funext i; exact mul_left_comm _ z _

theorem scaled (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    omega (b.trans (rescale f hf)) = form b (Matrix.diagonal fun i => (f i : ℂ)) := by
  have he (v w : E) : matrixForm 1 (rescale f hf (b v)) (rescale f hf (b w)) =
      diagonalForm f (b v) (b w) := by
    simp only [matrixForm, one_mulVec, dotProduct, diagonalForm, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change star ((Real.sqrt (f i) : ℂ) * b w i) * ((Real.sqrt (f i) : ℂ) * b v i) = _
    rw [Complex.star_def, map_mul, conj_ofReal]
    have hs : (Real.sqrt (f i) : ℂ) ^ 2 = (f i : ℂ) := by
      rw [← ofReal_pow,Real.sq_sqrt (hf i).le]
    conv_rhs => rw [← hs]
    ring
  apply ext₂
  intro v w
  have hd : (Matrix.diagonal (fun i => (f i : ℂ))).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext; simp [Pi.star_apply])
  rw [omega,form_apply _ Matrix.isHermitian_one,form_apply b hd,matrixForm_diagonal,
    LinearEquiv.trans_apply,LinearEquiv.trans_apply,he]

def unitary (h : Positive a) : E ≃ₗ[ℂ] (ι → ℂ) :=
  (spectral b (h.herm b)).trans (rescale (h.values b) (h.values_pos b))

theorem unitary_spec (h : Positive a) : omega (h.unitary b) = a := by
  unfold unitary
  rw [scaled]
  exact (h.normal b).symm

end Positive

omit [FiniteDimensional ℝ E] in
theorem line_real_smul (a : Piece E 2) (r : ℝ) (v : E) :
    thetaEntry a (r • v) = r^2 * thetaEntry a v := by
  rw [thetaEntry,thetaEntry,smul_comm I r,real_left,flip a (r • (I • v)) v,real_left,
    flip a (I • v) v, mul_neg, Complex.neg_re, Complex.neg_re]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

/-- Local lengths required in the uniform estimates. Only continuity at
the chart center and positive definiteness there are used. -/
def chartLength {M : Type} [TopologicalSpace M] {y : M} (a : M → Piece E 2)
    (hc : ContinuousAt a y) (hp : Positive (a y)) : Length E y where
  size x v := Real.sqrt (thetaEntry (a x) v)
  continuous v _ := by
    have ht : Continuous (fun p : M × E => ![p.2, I • p.2]) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_snd
      · exact continuous_snd.const_smul I
    have ha : ContinuousAt (fun p : M × E => a p.1) (y,v) :=
      hc.comp (x := (y,v)) continuousAt_fst
    have he := ha.eval ht.continuousAt
    exact (Complex.continuous_re.continuousAt.comp he).sqrt
  positive v hv := Real.sqrt_pos.mpr (hp.pos v (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)))
  homogeneous := Eventually.of_forall fun x v r hr => by
    rw [line_real_smul, Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr.le]

end DivisorNeighborhoods.Kahler
