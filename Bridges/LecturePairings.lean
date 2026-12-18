module

public import Bridges.LectureCovariant
public import Bridges.Pointwise

/-!
# The matrix identities calculate the coefficients used by LocalForms

The reader in the real proof need only be linear and normalized on ωⁿ/n!.
The formulas below compute its values using the ANNS determinant, for any
representation satisfying those requirements.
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

variable {n : ℕ} {a d : Piece (H n) 2} {A : Mat n}

/-- Single and double insertions with the undivided metric powers of §4. -/
def traceDensity (A B : Mat n) : ℝ :=
  (((n-1).factorial : ℂ) * (A⁻¹ * B).trace).re

def mixedDensity (A B C : Mat n) : ℝ :=
  (((n-2).factorial : ℂ) * traceProduct (A⁻¹ * B) (A⁻¹ * C)).re

theorem trace_covariant (hn : 1 ≤ n) (ha : A.PosDef) (hd : Real11 d) :
    put d * realize n (ppForm singleRow A) ^ (n-1) =
      (((n-1).factorial : ℂ) * (A⁻¹ * covariant d).trace) •
        realize n (riemannianVolume A) := by
  have e := Pencil.trace A (A⁻¹ * covariant d) hn
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),
    ← riemannianVolume_eq ha] at e
  rw [← covariant_realize hd, ← map_pow, ← map_mul, e, map_smul]

theorem mixed_covariant (hn : 2 ≤ n) (ha : A.PosDef) (hd : Real11 d) (he : Real11 a) :
    put d * (put a * realize n (ppForm singleRow A) ^ (n-2)) =
      (((n-2).factorial : ℂ) * traceProduct (A⁻¹ * covariant d) (A⁻¹ * covariant a)) •
        realize n (riemannianVolume A) := by
  have e := Pencil.mixed A (A⁻¹ * covariant d) (A⁻¹ * covariant a) hn
  have hz := isUnit_iff_ne_zero.mpr ha.det_pos.ne'
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ hz, Matrix.mul_nonsing_inv_cancel_left _ _ hz,
    ← riemannianVolume_eq ha,
    Matrix.trace_mul_comm (A⁻¹ * covariant a) (A⁻¹ * covariant d)] at e
  rw [← covariant_realize hd, ← covariant_realize he, ← map_pow, ← map_mul,
    ← map_mul, ← mul_assoc, e, map_smul]
  rfl

open Forms Transfer MeasureTheory

variable {X B : Type} [Ring B] [MeasurableSpace X] {D : Calculus B} {I : Integration D}
    {ν : Measure X} {u : X → ℝ} {v : Volume I ν u} {x : X}
    {b : H n ≃ₗ[ℂ] (Fin n → ℂ)} {M N W Z : B}

theorem volume_covariant (b : H n ≃ₗ[ℂ] (Fin n → ℂ)) :
    realize n (riemannianVolume (covariant (Kahler.omega b))) = vol b := by
  rw [remark_1_25_volume (covariant_pos (omega_positive b)), map_smul, map_pow,
    covariant_realize (omega_positive b).toReal11, vol, Fintype.card_fin, divided]

theorem read_trace (r : Reading v x b) (hn : 1 ≤ n)
    (hM : r.ev M = put d) (hd : Real11 d)
    (hZ : r.ev Z = put (Kahler.omega b) ^ (n-1)) :
    v.coeff (M * Z) x = traceDensity (covariant (Kahler.omega b)) (covariant d) := by
  have h := omega_positive b
  have e := trace_covariant hn (covariant_pos h) hd
  rw [covariant_realize h.toReal11, volume_covariant] at e
  rw [r.represents, map_mul, hM, hZ, e, map_smul, r.normal, smul_eq_mul, mul_one]
  rfl

theorem read_mixed (r : Reading v x b) (hn : 2 ≤ n)
    (hM : r.ev M = put d) (hd : Real11 d) (hN : r.ev N = put a) (ha : Real11 a)
    (hW : r.ev W = put (Kahler.omega b) ^ (n-2)) :
    v.coeff (M * (N * W)) x =
      mixedDensity (covariant (Kahler.omega b)) (covariant d) (covariant a) := by
  have h := omega_positive b
  have e := mixed_covariant hn (covariant_pos h) hd ha
  rw [covariant_realize h.toReal11, volume_covariant] at e
  rw [r.represents, map_mul r.ev, map_mul r.ev, hM, hN, hW, e, map_smul, r.normal, smul_eq_mul, mul_one]
  rfl

end DivisorNeighborhoods.Lecture
