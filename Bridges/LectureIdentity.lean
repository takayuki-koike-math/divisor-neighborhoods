module

public import Bridges.LectureQuadratic
public import Bridges.RealAxes

/-!
# Equation (2.2) inside the ANNS algebra

The input may be any real element of bidegree (1,1), including an
indefinite form. Its Hermitian matrix and the alternating representative
are recovered from that element.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent Bidegree OneOne
open Exterior Complex Kahler
open scoped Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
variable {n : ℕ} {A : Mat n} {v w : Alg n}

/-- Inverse of the single-row presentation of a (1,1)-form. -/
def matrix11 (v : Alg n) : Mat n :=
  fun i j => (exteriorBasis n).repr v
    (Bidegree.code (singleIndex n i) (singleIndex n j)) / I

theorem recover11 (hv : ofType 1 1 v) : ppForm singleRow (matrix11 v) = v := by
  apply (exteriorBasis n).ext_elem
  intro S
  obtain ⟨p,q,J,K,rfl⟩ := exterior_decode S
  by_cases h : (p,q) = (1,1)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    obtain ⟨i,rfl⟩ := (singleIndex n).surjective J
    obtain ⟨j,rfl⟩ := (singleIndex n).surjective K
    rw [repr_single,matrix11,div_mul_cancel₀ _ I_ne_zero]
  · have ha := LinearMap.mem_ker.mp (outside_degree h J K hv)
    have hb := LinearMap.mem_ker.mp (outside_degree h J K
      (ofType_iff.mpr (matrix_mem (matrix11 v))))
    rw [readCoeff_apply,smul_eq_mul,mul_one] at ha hb
    exact hb.trans ha.symm

theorem real_matrix (hv : ofType 1 1 v) (hr : barAlg n v = v) :
    (matrix11 v).IsHermitian := by
  rw [← formula_95_real,recover11 hv,hr]

theorem realize_type11 (hv : ofType 1 1 v) : realize n v = put (realize11 v) := by
  rw [← recover11 hv,realize_agrees]

theorem type11_real (hv : ofType 1 1 v) (hr : barAlg n v = v) :
    Real11 (realize11 v) := by
  rw [← recover11 hv,realize11_ppForm (fun _ : H n => matrix11 v) 0]
  exact alternating_real (real_matrix hv hr)

theorem type11_quadratic (hv : ofType 1 1 v) (hr : barAlg n v = v) (z : H n) :
    complexLevi (quadratic (matrix11 v)) z = v :=
  (quadratic_form (real_matrix hv hr) z).trans (recover11 hv)

theorem trace_normalized (hn : 1 ≤ n) (ha : A.PosDef) (hv : ofType 1 1 v) (hr : barAlg n v = v) :
    v * divided (ppForm singleRow A) (n-1) =
      (contraction (frame ha) (realize11 v) : ℂ) • riemannianVolume A := by
  have hm := paired_mul (ofType_iff.mp hv) (matrix_power_mem A (n-1))
  rw [show 1+(n-1) = n by omega] at hm
  have he := trace_top (frame ha) (by simpa using hn) (type11_real hv hr)
  rw [Coefficients.zFactor,Fintype.card_fin,ofReal_mul,ofReal_natCast] at he
  have he' : v * ppForm singleRow A ^ (n-1) =
      (((n-1).factorial : ℂ) * (contraction (frame ha) (realize11 v) : ℂ)) •
        riemannianVolume A := by
    apply coefficient ha hm
    rw [map_mul,map_pow,realize_metric ha,realize_type11 hv]
    exact he
  rw [divided,mul_smul_comm,he',smul_smul,← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero _),one_mul]

theorem equation_2_2 (hn : 2 ≤ n) (ha : A.PosDef) (hv : ofType 1 1 v) (hr : barAlg n v = v) :
    v ^ 2 * divided (ppForm singleRow A) (n-2) =
      ((contraction (frame ha) (realize11 v) ^ 2 -
        twoNormSq (frame ha) (realize11 v) : ℝ) : ℂ) • riemannianVolume A := by
  have hm := paired_mul (paired_mul (ofType_iff.mp hv) (ofType_iff.mp hv))
    ((paired n (n-2)).smul_mem (((n-2).factorial:ℂ)⁻¹) (matrix_power_mem A (n-2)))
  rw [show 1+1+(n-2) = n by omega,← sq] at hm
  apply coefficient ha hm
  have he := Kahler.equation_2_2 (frame ha) (by simpa using hn) (type11_real hv hr)
  rw [Fintype.card_fin] at he
  rw [map_mul,map_pow,map_smul,map_pow,realize_metric ha,realize_type11 hv]
  exact he

theorem realize11_zero_iff (hv : ofType 1 1 v) :
    realize11 v = 0 ↔ v = 0 := by
  constructor
  · intro hz
    let a := fun _ : H n => matrix11 v
    have hh : NormalCoordinates.form a 0 = 0 := by
      rw [← realize11_ppForm a 0,show a 0 = matrix11 v from rfl,recover11 hv,hz]
    have he : matrix11 v = 0 := by
      ext i j
      have hp := fundamental_polar a 0 (e i) (e j)
      rw [hh,Real11.polar,OneOne.h_e] at hp
      simpa using hp.symm
    rw [← recover11 hv,he]
    simp [ppForm]
  · rintro rfl
    simp [realize11]

/-- The sign and equality case for a primitive real form, as used in §2. -/
theorem primitive_square (hn : 2 ≤ n) (ha : A.PosDef)
    (hv : ofType 1 1 v) (hr : barAlg n v = v)
    (ht : contraction (frame ha) (realize11 v) = 0) :
    let b := v ^ 2 * divided (ppForm singleRow A) (n-2)
    (density n b / A.det).re ≤ 0 ∧ (b = 0 ↔ v = 0) := by
  intro b
  have he := equation_2_2 hn ha hv hr
  rw [ht,zero_pow (by decide : 2 ≠ 0),zero_sub] at he
  have hv' := type11_real hv hr
  have hp := twoNormSq_nonneg (frame ha) hv'
  have hne : riemannianVolume A ≠ 0 := by
    intro hz
    exact volume_ne (frame ha) ((realize_divided ha).symm.trans
      ((congrArg (realize n) hz).trans (map_zero _)))
  rw [show b = _ from he,smul_eq_zero,or_iff_left hne,ofReal_eq_zero,neg_eq_zero,
    twoNormSq_zero_iff (frame ha) hv',realize11_zero_iff hv]
  rw [riemannianVolume_eq ha,map_smul,map_smul,density_volume,
    smul_eq_mul,smul_eq_mul,mul_one,mul_div_cancel_right₀ _ ha.det_pos.ne',ofReal_re]
  exact ⟨neg_nonpos.mpr hp,Iff.rfl⟩

theorem mixed_normalized (hn : 2 ≤ n) (ha : A.PosDef) (hv : ofType 1 1 v)
    (hr : barAlg n v = v) (hw : ofType 1 1 w) (hs : barAlg n w = w) :
    let h := type11_real hv hr
    let b := frame ha
    w * v * divided (ppForm singleRow A) (n-2) =
      (Coefficients.pair (h.values b) (Coefficients.thetaEntry (realize11 w) ∘
        axis (spectral b (h.herm b))) : ℂ) • riemannianVolume A := by
  intro h b
  have hm := paired_mul (ofType_iff.mp hw)
    (paired_mul (ofType_iff.mp hv) (matrix_power_mem A (n-2)))
  rw [show 1+(1+(n-2)) = n by omega] at hm
  have he := mixed_top b (by simpa using hn) h (type11_real hw hs)
  rw [Coefficients.wFactor,Fintype.card_fin,ofReal_mul,ofReal_natCast] at he
  let q : ℂ := Coefficients.pair (h.values b) (Coefficients.thetaEntry (realize11 w) ∘
    axis (spectral b (h.herm b)))
  have he' : w * (v * ppForm singleRow A ^ (n-2)) =
      (((n-2).factorial : ℂ) * q) • riemannianVolume A := by
    apply coefficient ha hm
    rw [map_mul,map_mul,map_pow,realize_metric ha,realize_type11 hv,realize_type11 hw]
    exact he
  rw [divided,mul_smul_comm,mul_assoc,he',smul_smul,← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero _),one_mul]

end DivisorNeighborhoods.Lecture
