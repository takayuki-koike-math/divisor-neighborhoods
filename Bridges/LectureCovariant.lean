module

public import Bridges.LectureLeviTrace
public import Bridges.Quadratic

/-!
# From real alternating forms back to the ANNS matrices of (95)

Recover the matrix in the point chart by polarization. In particular
the matrix of dψ ∧ dᶜψ is a semipositive outer product of rank at most
one, with the normalization dᶜψ = −dψ ∘ J/(4π) used in version 7.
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

open Complex
variable {n : ℕ} {d : Piece (H n) 2}

/-- Coefficient of i dzᵢ ∧ d̄zⱼ in a real form of type (1,1). -/
def covariant (d : Piece (H n) 2) : Mat n :=
  fun i j => Real11.polar d (e i) (e j) / 2

theorem covariant_hermitian (hd : Real11 d) : (covariant d).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, covariant, star_div₀, hd.polar_star]
  simp [covariant]

theorem covariant_form (a : H n → Mat n) (z : H n) :
    covariant (NormalCoordinates.form a z) = a z := by
  ext i j
  exact (NormalCoordinates.recover a z (e i) (e j)).symm.trans (OneOne.h_e _ _ _)

theorem covariant_recover (hd : Real11 d) :
    NormalCoordinates.form (fun _ : H n => covariant d) 0 = d := by
  let b := LinearEquiv.refl ℂ (H n)
  have hm (s : Piece (H n) 2) (hs : Real11 s) :
      hs.matrix b = (2 : ℂ) • (covariant s)ᵀ := by
    ext i j
    simp only [Real11.matrix, ANNS.HermitianSignature.formMatrix,
      Module.Basis.coe_ofEquivFun, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    change Real11.polar s (e j) (e i) = (2 : ℂ) * (Real11.polar s (e j) (e i) / 2)
    ring
  have hs := fundamental_real (a := fun _ : H n => covariant d) (z := 0)
    (covariant_hermitian hd)
  have he : hs.matrix b = hd.matrix b := by
    rw [hm _ hs, hm _ hd, covariant_form]
  exact (hs.recover b).symm.trans ((congrArg (Kahler.form b) he).trans (hd.recover b))

theorem covariant_realize (hd : Real11 d) :
    realize n (ppForm singleRow (covariant d)) = put d := by
  rw [realize_matrix (fun _ : H n => covariant d) 0, covariant_recover hd]

theorem covariant_pos (hd : Positive d) : (covariant d).PosDef := by
  have ht : (covariant d)ᵀ.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos (covariant_hermitian hd.toReal11).transpose
    intro u hu
    change 0 < OneOne.h (covariant d) u u
    rw [NormalCoordinates.recover (fun _ : H n => covariant d) 0, covariant_recover hd.toReal11]
    have hz : d ![u,u] = 0 := by
      have hf := flip d u u
      linear_combination hf / 2
    rw [hz, mul_zero, sub_zero, Complex.pos_iff, Complex.div_ofNat_re, Complex.div_ofNat_im,
      hd.real, zero_div]
    exact ⟨half_pos (hd.pos u hu), rfl⟩
  simpa using ht.transpose

theorem covariant_levi {f : H n → ℝ} {z : H n} (hf : ContDiffAt ℝ 2 f z) :
    covariant (Connection.ddc f z) = matrix11 (complexLevi f z) := by
  rw [levi_matrix]
  ext i j
  change Real11.polar (Connection.ddc f z) (e i) (e j) / 2 =
    (2 * (Real.pi : ℂ))⁻¹ * Hypersurface.form f z (e i) (e j)
  rw [levi_pair hf]
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- Twice the complex-linear part of a real covector on coordinate axes. -/
def gradientVector (g : H n →L[ℝ] ℝ) : H n :=
  fun i => (g (e i) : ℂ) - I * g (I • e i)

theorem radial_matrix (g : H n →L[ℝ] ℝ) :
    covariant (radialForm g) =
      ((8 * Real.pi)⁻¹ : ℝ) • Matrix.vecMulVec (gradientVector g) (star (gradientVector g)) := by
  ext i j
  rw [covariant, Real11.polar, radial_apply, radial_apply, smul_smul, I_mul_I,
    neg_one_smul, map_neg, Matrix.smul_apply, Complex.real_smul, Matrix.vecMulVec_apply,
    Pi.star_apply, Complex.star_def]
  simp only [gradientVector, map_sub, map_mul, conj_ofReal, conj_I]
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring_nf
  simp only [I_sq]
  ring

theorem radial_nonneg (g : H n →L[ℝ] ℝ) : (covariant (radialForm g)).PosSemidef := by
  rw [radial_matrix]
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by positivity)

theorem radial_rank (g : H n →L[ℝ] ℝ) : (covariant (radialForm g)).rank ≤ 1 := by
  rw [radial_matrix, ← Complex.coe_smul, Hypersurface.rank_scale _ (by positivity)]
  exact Matrix.rank_vecMulVec_le _ _

end DivisorNeighborhoods.Lecture
