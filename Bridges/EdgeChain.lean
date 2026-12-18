module

public import Bridges.EdgeRadialTop

/-!
# Composition in degree (1,1) and (2,2)

The two terms in the square of a smooth reparametrization can be tested
using the smooth truncations of section 4, even at a critical point.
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


open Coefficients
open scoped Topology ContDiff
variable {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X] {u : X → ℝ} {x : X}

theorem levi_reparam (hu : SmoothAt (H n) u x) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    levi (H n) (φ ∘ u) x = ((deriv φ (u x) : ℝ) : ℂ) • levi (H n) u x +
      ((deriv (deriv φ) (u x) : ℝ) : ℂ) • radialForm (diff (H n) u x) := by
  apply ext₂
  intro v w
  rw [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply,radial_apply]
  have hc := (hu.comp hφ).two
  unfold levi diff
  rw [ddc_eval hc,ddc_eval hu.two]
  change (((fderiv ℝ (fderiv ℝ (φ ∘ localFn (H n) u x)) _ w _ -
      fderiv ℝ (fderiv ℝ (φ ∘ localFn (H n) u x)) _ v _) / _ : ℝ) : ℂ) = _
  rw [chain₂ hφ hu.two,chain₂ hφ hu.two,localFn_center]
  push_cast
  ring

theorem hessian_reparam (hu : SmoothAt (H n) u x) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    hessianMatrix n (φ ∘ u) x = ((deriv φ (u x) : ℝ) : ℂ) • hessianMatrix n u x +
      ((deriv (deriv φ) (u x) : ℝ) : ℂ) • gradientMatrix n u x := by
  have he : gradientMatrix n u x = covariant (radialForm (diff (H n) u x)) :=
    (radial_matrix _).symm
  rw [← hessian_covariant (hu.comp hφ),← hessian_covariant hu,he,levi_reparam hu hφ]
  ext i j
  simp only [covariant, Real11.polar, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply]
  ring

theorem ddcu_form (u : X → ℝ) (x : X) :
    ddcu n u x = ppForm singleRow (hessianMatrix n u x) := by
  have hv : ofType 1 1 (ddcu n u x) := ofType_iff.mpr (complexLevi_mem _ _)
  rw [← hessian_read, recover11 hv]

theorem ddcu_reparam (hu : SmoothAt (H n) u x) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ddcu n (φ ∘ u) x = ((deriv φ (u x) : ℝ) : ℂ) • ddcu n u x +
      ((deriv (deriv φ) (u x) : ℝ) : ℂ) • radial11 n u x := by
  rw [ddcu_form,ddcu_form,hessian_reparam hu hφ,Pencil.form_add_smul,radial11]
  simp only [ppForm,Matrix.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

theorem square_reparam (hu : SmoothAt (H n) u x) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ddcu n (φ ∘ u) x ^ 2 = ((deriv φ (u x) : ℝ) : ℂ) ^ 2 • (ddcu n u x ^ 2) +
      (2 * ((deriv φ (u x) : ℝ) : ℂ) * ((deriv (deriv φ) (u x) : ℝ) : ℂ)) •
        (radial11 n u x * ddcu n u x) := by
  have he : Commute (ddcu n u x) (radial11 n u x) := by
    rw [ddcu_form,radial11]
    exact Pencil.commute _ _
  rw [ddcu_reparam hu hφ,sq,add_mul,mul_add,mul_add]
  simp only [smul_mul_assoc,mul_smul_comm,he.eq,← sq,_root_.smul_pow,radial_nilpotent,smul_zero,add_zero]
  rw [add_assoc,smul_smul,smul_smul,← add_smul]
  congr 2
  ring

end DivisorNeighborhoods.Lecture
