module

public import Bridges.LectureWedge
public import Bridges.Quadratic

/-!
# Checking ANNS III.1 on Hermitian quadratic potentials

Every Hermitian matrix supplies a test potential. Its complex Hessian is
computed by differentiating, including the factors 2 and π. For the
Euclidean real metric the Hermitian matrix is one half the identity.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent Bidegree OneOne
open Exterior Complex Kahler
open scoped Matrix ComplexOrder ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
variable {n : ℕ} {A : Mat n} {z : H n}

def alternating (A : Mat n) : Piece (H n) 2 :=
  NormalCoordinates.form (fun _ : H n => A) 0

theorem alternating_real (ha : A.IsHermitian) : Real11 (alternating A) :=
  fundamental_real (a := fun _ : H n => A) (z := 0) ha

def quadratic (A : Mat n) : H n → ℝ := Constant.potential (alternating A)

theorem quadratic_value (ha : A.IsHermitian) (z : H n) :
    quadratic A z = Real.pi * OneOne.g A z z := by
  rw [quadratic,Constant.potential,Constant.B_apply]
  exact congrArg (Real.pi * ·)
    (fundamental_length (a := fun _ : H n => A) (z := 0) ha z)

theorem quadratic_ddc (ha : A.IsHermitian) (z : H n) :
    Connection.ddc (quadratic A) z = alternating A :=
  Constant.ddc _ (alternating_real ha) z

theorem quadratic_matrix (ha : A.IsHermitian) (z : H n) :
    Levi.hessian (Hypersurface.lift (quadratic A)) z = (2 * (Real.pi:ℂ)) • A := by
  have hs : ContDiffAt ℝ 2 (quadratic A) z :=
    ((Constant.smooth (alternating A)).of_le (by simp)).contDiffAt
  ext i j
  change Hypersurface.form (quadratic A) z (e i) (e j) = (2 * (Real.pi:ℂ)) * A i j
  rw [levi_pair hs,quadratic_ddc ha,alternating,fundamental_polar,OneOne.h_e]
  ring

theorem quadratic_form (ha : A.IsHermitian) (z : H n) :
    complexLevi (quadratic A) z = ppForm singleRow A := by
  rw [complexLevi,quadratic_matrix ha]
  have hp : (2 * (Real.pi:ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  simp only [ppForm,Matrix.smul_apply,Finset.smul_sum,smul_eq_mul,smul_smul,
    inv_mul_cancel_left₀ hp]

def euclidean (n : ℕ) : Mat n := (1/2 : ℂ) • (1 : Mat n)

theorem euclidean_pos (n : ℕ) : (euclidean n).PosDef :=
  Matrix.PosDef.one.smul (by norm_num : 0 < (1/2:ℂ))

theorem euclidean_value (z : H n) :
    quadratic (euclidean n) z = Real.pi * ∑ i, ‖z i‖ ^ 2 := by
  rw [quadratic_value (euclidean_pos n).isHermitian]
  congr 1
  simp only [OneOne.g_eq,OneOne.h_matrix,euclidean,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_smul,smul_eq_mul]
  simp [dotProduct,Complex.mul_re,Complex.sq_norm,Complex.normSq_apply]

theorem quadratic_square (hn : 2 ≤ n) (ha : A.PosDef) (z : H n) :
    complexLevi (quadratic A) z ^ 2 * ppForm singleRow A ^ (n-2) =
      (n.factorial : ℂ) • riemannianVolume A := by
  rw [quadratic_form ha.isHermitian,← pow_add,show 2 + (n-2) = n by omega,
    remark_1_25_volume ha,smul_inv_smul₀ (by exact_mod_cast Nat.factorial_ne_zero _)]

theorem dimension_two (z : H 2) :
    let u := fun x : H 2 => Real.pi * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)
    density 2 (complexLevi u z ^ 2) = (1/2 : ℂ) ∧
      complexLevi u z ^ 2 = (2 : ℂ) • orientedVolume 2 := by
  intro u
  have hu : u = quadratic (euclidean 2) := by
    funext x
    rw [euclidean_value,Fin.sum_univ_two]
  have hd : (euclidean 2).det = (1/4 : ℂ) := by
    rw [euclidean,Matrix.det_smul,Matrix.det_one,Fintype.card_fin]
    norm_num
  have he := quadratic_square (by decide : 2 ≤ 2) (euclidean_pos 2) z
  rw [riemannianVolume_eq (euclidean_pos 2),hd,smul_smul] at he
  norm_num [Nat.factorial] at he
  rw [hu,he,map_smul,density_volume,smul_eq_mul,mul_one,volume_real,smul_smul]
  norm_num

end DivisorNeighborhoods.Lecture
