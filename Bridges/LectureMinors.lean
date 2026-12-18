module

public import Bridges.LectureMatrix
public import Oka.RankByMinors

/-!
# Row and column operations on a complex (1,1)-form

Use the two summands of the complexified cotangent space independently.
In particular a minor need not have the same rows and columns. These are
algebra maps, with no claim that they come from a holomorphic change of
coordinates.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent Bidegree OneOne
open Matrix ExteriorAlgebra
namespace RowColumn
open scoped Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

variable {n m : ℕ} (P : Matrix (Fin m) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin m) ℂ)

/-- Apply the row and column maps separately to the two types of letters. -/
def letters : Letters n →ₗ[ℂ] Letters m :=
  (letter .hol).comp (Pᵀ.vecMulLinear.comp (splitHol n)) +
    (letter .anti).comp (Q.vecMulLinear.comp (splitAnti n))

abbrev act : Alg n →ₐ[ℂ] Alg m := ExteriorAlgebra.map (letters P Q)

theorem hol (v : H n) :
    act P Q (gen .hol v) = gen .hol (v ᵥ* Pᵀ) := by
  have hl : splitHol n (letter .hol v) = v := funext fun _ => Fin.append_left ..
  have hr : splitAnti n (letter .hol v) = 0 := funext fun _ => Fin.append_right ..
  simp only [gen, act, map_apply_ι, letters, LinearMap.add_apply, LinearMap.comp_apply,
    hl, hr, map_zero, add_zero]
  rfl

theorem anti (v : H n) :
    act P Q (gen .anti v) = gen .anti (v ᵥ* Q) := by
  have hl : splitHol n (letter .anti v) = 0 := funext fun _ => Fin.append_left ..
  have hr : splitAnti n (letter .anti v) = v := funext fun _ => Fin.append_right ..
  simp only [gen, act, map_apply_ι, letters, LinearMap.add_apply, LinearMap.comp_apply,
    hl, hr, map_zero, zero_add]
  rfl

theorem row (A : Mat n) (i : Fin n) :
    act P Q (omegaRow A i) =
      ∑ j, Complex.I • (gen .hol (e j) * gen .anti (P j i • (A * Q).row i)) := by
  rw [omegaRow, map_smul, map_mul, anti, hol, e, single_one_vecMul, gen_sum,
    Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_mul_assoc, gen, map_smul, mul_smul_comm, basisGen, e, Matrix.row,
    transpose_apply]
  rfl

theorem form (A : Mat n) :
    act P Q (ppForm singleRow A) = ppForm singleRow (P * A * Q) := by
  rw [omega_rows, omega_rows, map_sum]
  simp only [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have he : (P * A * Q).row j = ∑ i, P j i • (A * Q).row i := by
    ext k
    rw [Matrix.mul_assoc]
    simp only [Matrix.row, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [omegaRow, he]
  simp only [gen, map_sum, Finset.mul_sum, Finset.smul_sum]

/-- Projection onto the holomorphic rows u and antiholomorphic columns v. -/
def pick (u v : Fin m → Fin n) : Alg n →ₐ[ℂ] Alg m :=
  act ((1 : Mat n).submatrix u id) ((1 : Mat n).submatrix id v)

theorem pick_form (A : Mat n) (u v : Fin m → Fin n) :
    pick u v (ppForm singleRow A) = ppForm singleRow (A.submatrix u v) := by
  have hl : (1 : Mat n).submatrix u id * A = A.submatrix u id := by
    simpa using (Matrix.submatrix_mul (1 : Mat n) A u id id Function.bijective_id).symm
  have hr : A.submatrix u id * (1 : Mat n).submatrix id v = A.submatrix u v := by
    simpa using (Matrix.submatrix_mul A 1 u id v Function.bijective_id).symm
  rw [pick, form, hl, hr]

/-- Includes repeated rows or columns, and also the constant term m = 0. -/
theorem minor (A : Mat n) (u v : Fin m → Fin n) :
    density m (pick u v (ppForm singleRow A ^ m)) =
      (m.factorial : ℂ) * (A.submatrix u v).det := by
  rw [map_pow, pick_form, omega_power, map_nsmul, nsmul_eq_mul, map_smul,
    density_volume, smul_eq_mul, mul_one]

/-- A rank factorization of a matrix through its image. -/
theorem factor (A : Mat n) :
    ∃ (U : Matrix (Fin n) (Fin A.rank) ℂ) (V : Matrix (Fin A.rank) (Fin n) ℂ), U * V = A := by
  rw [← Matrix.finrank_range_mulVecLin A]
  let b := (Module.finBasis ℂ (LinearMap.range A.mulVecLin)).equivFun
  let f := (LinearMap.range A.mulVecLin).subtype.comp b.symm.toLinearMap
  let g := b.toLinearMap.comp A.mulVecLin.rangeRestrict
  refine ⟨LinearMap.toMatrix' f, LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  change (b.symm (b (A.mulVecLin.rangeRestrict x))).val = A.mulVecLin x
  rw [b.symm_apply_apply]
  rfl

end RowColumn
end DivisorNeighborhoods.Lecture
