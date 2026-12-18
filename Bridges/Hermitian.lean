module

public import ANNS.ChapterI.HermitianSignature
public import Bridges.Total
public import Bridges.Cells
public import Bridges.Coefficients

/-!
# Hermitian matrices and the scalar exterior product

In complex coordinates b a Hermitian matrix A denotes the real (1,1)
form (i/2) ∑ Aⱼᵢ dzᵢ ∧ d z̄ⱼ. Evaluation on (v,iv) is the quadratic
form of A. Changing to ANNS eigen-coordinates leaves ω fixed.
-/

@[expose] public section
noncomputable section
open ANNS.HermitianSignature ANNS.ScalarExteriorProduct
open Matrix Complex
open scoped ComplexConjugate
namespace DivisorNeighborhoods.Kahler
open Exterior

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
    (b : E ≃ₗ[ℂ] (ι → ℂ))

/-- Real tangent vectors giving a unitary frame in b-coordinates. -/
def axis (i : ι) : E := b.symm (Pi.single i 1)

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype ι] in
@[simp] theorem axis_apply (i : ι) : b (axis b i) = Pi.single i 1 :=
  b.apply_symm_apply _

def coord (i : ι) : E →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (((LinearMap.proj i).comp b.toLinearMap).restrictScalars ℝ)

def row (i : ι) : Piece E 1 :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) ((I / 2) • coord b i)

def col (i : ι) : Piece E 1 :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
    (conjCLE.toContinuousLinearMap.comp (coord b i))

def cells : Cells ι (Total E) where
  row i := put (row b i)
  col i := put (col b i)
  rr _ _ := one_swap _ _
  rc _ _ := one_swap _ _
  cc _ _ := one_swap _ _
  rr_zero _ := one_sq _
  cc_zero _ := one_sq _

/-- A genuine ANNS alternating form of degree two. -/
def form (A : Matrix ι ι ℂ) : Piece E 2 :=
  ∑ i, ∑ j, A j i • wedge (row b i) (col b j)

omit [DecidableEq ι] in
theorem put_form (A : Matrix ι ι ℂ) : put (form b A) = (cells b).form A := by
  simp only [form, map_sum, map_smul, Cells.form]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun t : Total E => A j i • t) (put_mul (row b i) (col b j)).symm

def omega := form b 1

theorem put_omega : put (omega b) = (cells b).omega := by
  rw [omega,put_form,Cells.form_one]

omit [DecidableEq ι] in
private theorem form_apply' (A : Matrix ι ι ℂ) (v w : E) :
    form b A ![v,w] = I / 2 * (matrixForm A (b v) (b w) - matrixForm A (b w) (b v)) := by
  simp only [form, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, wedge_one_one, matrixForm, dotProduct, Pi.star_apply, mulVec, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  change A j i * (I / 2 * b v i * conj (b w j) - I / 2 * b w i * conj (b v j)) =
    I / 2 * (conj (b w j) * (A j i * b v i) - conj (b v j) * (A j i * b w i))
  ring

variable {A : Matrix ι ι ℂ}

omit [DecidableEq ι] in
theorem form_apply (hA : A.IsHermitian) (v w : E) :
    form b A ![v,w] = ((-(matrixForm A (b v) (b w)).im : ℝ) : ℂ) := by
  rw [form_apply', ← show star (matrixForm A (b v) (b w)) = matrixForm A (b w) (b v)
    from hA.star_dotProduct_mulVec_comm (b w) (b v)]
  generalize matrixForm A (b v) (b w) = z
  apply Complex.ext <;> simp
  ring

omit [DecidableEq ι] in
theorem form_line (hA : A.IsHermitian) (v : E) :
    form b A ![v,I • v] = ((matrixForm A (b v) (b v)).re : ℂ) := by
  rw [form_apply b hA, map_smul, matrixForm, star_smul, smul_dotProduct, Complex.star_def,
    Complex.conj_I, smul_eq_mul, neg_mul, Complex.neg_im, Complex.I_mul_im, neg_neg]
  rfl

theorem entry (hA : A.IsHermitian) (i : ι) :
    form b A ![axis b i, I • axis b i] = A i i := by
  have h : (A i i).im = 0 := by
    have he := congrArg Complex.im (hA.apply i i)
    rw [Complex.star_def, Complex.conj_im] at he
    linarith
  rw [form_line b hA, axis_apply]
  have hq : matrixForm A (Pi.single i 1) (Pi.single i 1) = A i i := by
    simp [matrixForm, mulVec, dotProduct, Pi.single_apply]
  rw [hq]
  exact Complex.ext rfl h.symm

/-- Change coordinates by the unitary in the ANNS spectral theorem. -/
def spectral (hA : A.IsHermitian) : E ≃ₗ[ℂ] (ι → ℂ) :=
  let f := Matrix.toLin' (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun x hx =>
    (eigenCoordinates_eq_zero_iff hA x).mp hx
  b.trans (LinearEquiv.ofBijective f ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩)

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
theorem spectral_apply (hA : A.IsHermitian) (v : E) :
    spectral b hA v = eigenCoordinates hA (b v) := rfl

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
theorem spectral_unitary (hA : A.IsHermitian) (v w : E) :
    matrixForm 1 (spectral b hA v) (spectral b hA w) = matrixForm 1 (b v) (b w) := by
  let U := hA.eigenvectorUnitary
  have he : (U : Matrix ι ι ℂ) * 1 * (U : Matrix ι ι ℂ)ᴴ = 1 := by
    rw [mul_one, ← Matrix.star_eq_conjTranspose]
    exact U.property.2
  exact (matrixForm_conjugate 1 U (b v) (b w)).symm.trans (by rw [he])

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
theorem ext₂ {a a' : Piece E 2} (h : ∀ x y, a ![x,y] = a' ![x,y]) : a = a' := by
  apply ContinuousAlternatingMap.ext
  intro v
  have he : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [he]
  exact h _ _

theorem omega_spectral (hA : A.IsHermitian) : omega (spectral b hA) = omega b := by
  apply ext₂
  intro v w
  rw [omega,omega,form_apply',form_apply',spectral_unitary,spectral_unitary]

theorem form_spectral (hA : A.IsHermitian) :
    form b A = form (spectral b hA) (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) := by
  apply ext₂
  intro v w
  rw [form_apply',form_apply',matrixForm_eq_diagonal hA,matrixForm_eq_diagonal hA,
    matrixForm_diagonal,matrixForm_diagonal]
  rfl

end DivisorNeighborhoods.Kahler
