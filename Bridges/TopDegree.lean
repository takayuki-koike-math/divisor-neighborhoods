module

public import Bridges.Type11

/-!
# The top two wedge identities in Kähler coordinates

All equalities hold in the total algebra of actual ANNS alternating forms.
The reference volume is ωⁿ/n!. Only one factor is diagonalized. In
particular the mixed formula does not require commuting endomorphisms.
-/

@[expose] public section
noncomputable section
open ANNS.HermitianSignature Matrix Complex
namespace DivisorNeighborhoods.Kahler
open Exterior Coefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
    (b : E ≃ₗ[ℂ] (ι → ℂ)) {a d : Piece E 2}

def vol : Total E := divided (put (omega b)) (Fintype.card ι)

theorem trace_top (hn : 1 ≤ Fintype.card ι) (ha : Real11 a) :
    put a * put (omega b) ^ (Fintype.card ι - 1) =
      ((zFactor ι * ∑ i, thetaEntry a (axis b i) : ℝ) : ℂ) • vol b := by
  let k := Fintype.card ι - 1
  have h : Fintype.card ι = k + 1 := by omega
  have he : put a = (cells b).form (ha.matrix b) := by rw [← put_form,ha.recover]
  erw [he,vol,put_omega,← scaled_divided (cells b).omega k, mul_smul_comm,Cells.single _ h,smul_smul]
  simp only [ha.diagonal, zFactor, ofReal_mul, ofReal_sum, ofReal_natCast]
  rw [← h]

theorem mixed_diagonal (hn : 2 ≤ Fintype.card ι) (hd : Real11 d) (eigs : ι → ℝ) :
    put d * (put (form b (Matrix.diagonal fun i => (eigs i : ℂ))) *
      put (omega b) ^ (Fintype.card ι - 2)) =
      ((wFactor ι * pair eigs (thetaEntry d ∘ axis b) : ℝ) : ℂ) • vol b := by
  let k := Fintype.card ι - 2
  have h : Fintype.card ι = k+2 := by omega
  have he : put d = (cells b).form (hd.matrix b) := by rw [← put_form,hd.recover]
  rw [he,put_form,Cells.form_diagonal (cells b) (fun i => (eigs i : ℂ)),vol,put_omega]
  have hsc := scaled_divided (cells b).omega k
  rw [← hsc, mul_smul_comm, mul_smul_comm,Cells.double (cells b) h,smul_smul]
  simp only [hd.diagonal, wFactor, pair, Function.comp_apply, ofReal_mul, ofReal_sum,
    ofReal_natCast, apply_ite Complex.ofReal, ofReal_zero]
  rw [← h]

theorem vol_spectral {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    vol (spectral b hA) = vol b := by rw [vol,vol,omega_spectral]

theorem mixed_top (hn : 2 ≤ Fintype.card ι) (ha : Real11 a) (hd : Real11 d) :
    put d * (put a * put (omega b) ^ (Fintype.card ι - 2)) =
      ((wFactor ι * pair (ha.values b)
        (thetaEntry d ∘ axis (spectral b (ha.herm b))) : ℝ) : ℂ) • vol b := by
  have he := mixed_diagonal (spectral b (ha.herm b)) hn hd (ha.values b)
  rw [← ha.normal b, omega_spectral, vol_spectral] at he
  exact he

theorem square_top (hn : 2 ≤ Fintype.card ι) (ha : Real11 a) :
    put a * (put a * put (omega b) ^ (Fintype.card ι - 2)) =
      ((wFactor ι * Trace.wedgeCoefficient (ha.values b) : ℝ) : ℂ) • vol b := by
  rw [mixed_top b hn ha ha, show thetaEntry a ∘ axis (spectral b (ha.herm b)) = ha.values b
    from funext (ha.eigen_line b)]
  rfl

theorem trace_eigen (hn : 1 ≤ Fintype.card ι) (ha : Real11 a) :
    put a * put (omega b) ^ (Fintype.card ι - 1) =
      ((zFactor ι * ∑ i, ha.values b i : ℝ) : ℂ) • vol b := by
  have he := trace_top (spectral b (ha.herm b)) hn ha
  simp only [omega_spectral, vol_spectral, ha.eigen_line] at he
  exact he

/-- The metric length squared in a Kähler chart. -/
def lengthSq (b : E ≃ₗ[ℂ] (ι → ℂ)) (v : E) := thetaEntry (omega b) v

theorem length_axis (i : ι) : lengthSq b (axis b i) = 1 := by
  unfold lengthSq thetaEntry omega
  rw [entry b Matrix.isHermitian_one i, Matrix.one_apply_eq,one_re]

theorem length_spectral {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    lengthSq b (axis (spectral b hA) i) = 1 := by
  have he := length_axis (spectral b hA) i
  unfold lengthSq at *
  rw [omega_spectral] at he
  exact he

end DivisorNeighborhoods.Kahler
