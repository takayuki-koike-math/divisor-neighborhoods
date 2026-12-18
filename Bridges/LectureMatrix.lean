module

public import Bridges.LectureDeterminant

/-!
# Trace and mixed top coefficients in arbitrary complex coordinates

The first three formulas are for complex (1,1)-forms. For real forms the
resulting traces agree with the intrinsic contraction, the metric norm in
(2.2) and the mixed coefficient computed in a unitary eigenbasis.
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

variable {n : ℕ} {A : Mat n} {v w : Alg n}

theorem matrix11_form (A : Mat n) : matrix11 (ppForm singleRow A) = A := by
  ext i j
  rw [matrix11, repr_single, mul_div_cancel_right₀ _ Complex.I_ne_zero]

/-- The endomorphism used to contract a covariant matrix with the metric.
The product order here is that of the coefficient matrix in (95). -/
def relativeMatrix (A : Mat n) (v : Alg n) : Mat n := A⁻¹ * matrix11 v

theorem form_relative (ha : A.PosDef) (hv : ofType 1 1 v) :
    ppForm singleRow (A * relativeMatrix A v) = v := by
  rw [relativeMatrix, Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr
    (ne_of_gt ha.det_pos)), recover11 hv]

/-- The ordinary generating polynomial of all the divided mixed powers
relative to the metric volume is det(1 + X A⁻¹B). -/
theorem divided_powers {k : ℕ} (hk : k ≤ n) (ha : A.PosDef) (hv : ofType 1 1 v) :
    divided v k * divided (ppForm singleRow A) (n-k) =
      (Pencil.detTest (relativeMatrix A v)).coeff k • riemannianVolume A := by
  have e := Pencil.powers A (relativeMatrix A v) hk
  have hz : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  rw [form_relative ha hv, ← riemannianVolume_eq ha, ← Nat.choose_mul_factorial_mul_factorial hk,
    Nat.cast_mul, Nat.cast_mul, mul_assoc (n.choose k : ℂ), mul_assoc, mul_smul] at e
  have f := smul_right_injective _ hz e
  rw [divided, divided, smul_mul_assoc, mul_smul_comm, f, smul_smul, smul_smul]
  congr 1
  have hu : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ht : ((n-k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

theorem matrix_trace (hn : 1 ≤ n) (ha : A.PosDef) (hv : ofType 1 1 v) :
    v * divided (ppForm singleRow A) (n-1) =
      (relativeMatrix A v).trace • riemannianVolume A := by
  have e := divided_powers hn ha hv
  rw [Pencil.det_one] at e
  simpa [divided] using e

/-- Mixed trace formula without a simultaneous eigenbasis or a reality
hypothesis on either of the two inserted forms. -/
theorem matrix_mixed (hn : 2 ≤ n) (ha : A.PosDef)
    (hv : ofType 1 1 v) (hw : ofType 1 1 w) :
    v * w * divided (ppForm singleRow A) (n-2) =
      ((relativeMatrix A v).trace * (relativeMatrix A w).trace -
        (relativeMatrix A v * relativeMatrix A w).trace) • riemannianVolume A := by
  have e := Pencil.mixed A (relativeMatrix A v) (relativeMatrix A w) hn
  rw [form_relative ha hv, form_relative ha hw, Matrix.trace_mul_comm,
    ← riemannianVolume_eq ha] at e
  rw [divided, mul_smul_comm, e, smul_smul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]

theorem matrix_square (hn : 2 ≤ n) (ha : A.PosDef) (hv : ofType 1 1 v) :
    v ^ 2 * divided (ppForm singleRow A) (n-2) =
      ((relativeMatrix A v).trace ^ 2 - ((relativeMatrix A v) ^ 2).trace) •
        riemannianVolume A := by
  simpa only [sq] using matrix_mixed hn ha hv hv

theorem volume_unique {b c : ℂ} (ha : A.PosDef) (hb : v = b • riemannianVolume A)
    (hc : v = c • riemannianVolume A) : b = c :=
  mul_right_cancel₀ (ne_of_gt ha.det_pos) ((density_eq ha hb).symm.trans (density_eq ha hc))

theorem trace_contraction (hn : 1 ≤ n) (ha : A.PosDef) (hv : ofType 1 1 v)
    (hr : barAlg n v = v) :
    (relativeMatrix A v).trace = (contraction (frame ha) (realize11 v) : ℂ) :=
  volume_unique ha (matrix_trace hn ha hv) (trace_normalized hn ha hv hr)

theorem trace_norm (hn : 2 ≤ n) (ha : A.PosDef) (hv : ofType 1 1 v)
    (hr : barAlg n v = v) :
    ((relativeMatrix A v) ^ 2).trace = (twoNormSq (frame ha) (realize11 v) : ℂ) := by
  have e := volume_unique ha (matrix_square hn ha hv) (equation_2_2 hn ha hv hr)
  rw [trace_contraction (by omega) ha hv hr, Complex.ofReal_sub, Complex.ofReal_pow] at e
  exact sub_right_injective e

theorem trace_pair (hn : 2 ≤ n) (ha : A.PosDef)
    (hv : ofType 1 1 v) (hr : barAlg n v = v) (hw : ofType 1 1 w) (hs : barAlg n w = w) :
    let h := type11_real hv hr
    let b := frame ha
    (relativeMatrix A w).trace * (relativeMatrix A v).trace -
      (relativeMatrix A w * relativeMatrix A v).trace =
      (Coefficients.pair (h.values b) (Coefficients.thetaEntry (realize11 w) ∘
        axis (spectral b (h.herm b))) : ℂ) :=
  volume_unique ha (matrix_mixed hn ha hw hv) (mixed_normalized hn ha hv hr hw hs)

end DivisorNeighborhoods.Lecture
