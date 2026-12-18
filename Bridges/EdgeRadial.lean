module

public import Bridges.EdgeRadialTrace

/-!
# The radial form in the ANNS exterior algebra

A single top coefficient suffices to test vanishing of the actual
(2,2)-form du ∧ dᶜu ∧ ddᶜu under semipositivity.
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
variable {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X] {u : X → ℝ} {x : X}

/-- du ∧ dᶜu in the ANNS (1,1) algebra, evaluated in the point chart. -/
def radial11 (n : ℕ) [ChartedSpace (H n) X] (u : X → ℝ) (x : X) :=
  ppForm singleRow (gradientMatrix n u x)

theorem radial_type (u : X → ℝ) (x : X) : ofType 1 1 (radial11 n u x) :=
  ofType_iff.mpr (matrix_mem _)

theorem realize_radial (u : X → ℝ) (x : X) :
    realize n (radial11 n u x) = put (radialForm (diff (H n) u x)) := by
  rw [← covariant_realize (radial_real (diff (H n) u x)),radial_matrix]
  rfl

theorem radial_nilpotent (u : X → ℝ) (x : X) : radial11 n u x ^ 2 = 0 := by
  rw [form_power_iff (radial_type u x),radial11,matrix11_form]
  exact Nat.lt_succ_of_le (by simpa only [radial_matrix,gradientMatrix] using radial_rank (diff (H n) u x))

theorem radial_critical (hg : diff (H n) u x = 0) : radial11 n u x = 0 := by
  have he : gradientVector (0 : H n →L[ℝ] ℝ) = 0 := by funext i; simp [gradientVector]
  simp [radial11,gradientMatrix,hg,he,ppForm]

theorem radial_multiple (hs : SmoothAt (H n) u x)
    (hp : ∀ v, 0 ≤ thetaEntry (levi (H n) u x) v) (ht : RegularFlat (H n) u x)
    (hg : diff (H n) u x ≠ 0) :
    ∃ r : ℝ, 0 ≤ r ∧ ddcu n u x = (r : ℂ) • radial11 n u x := by
  obtain ⟨r,⟨hr,he⟩,_⟩ := (regularFlat_iff hs hp).mp ht hg
  have hm : matrix11 (ddcu n u x) = (r : ℂ) • gradientMatrix n u x := by
    rw [ddcu,← covariant_levi hs.two]
    change covariant (levi (H n) u x) = _
    rw [he]
    have hgr : gradientMatrix n u x = covariant (radialForm (diff (H n) u x)) :=
      (radial_matrix _).symm
    rw [hgr]
    ext i j
    simp only [covariant, Real11.polar, Matrix.smul_apply, smul_eq_mul,
      ContinuousAlternatingMap.smul_apply]
    ring
  have h₁ : ofType 1 1 (ddcu n u x) := ofType_iff.mpr (complexLevi_mem _ _)
  refine ⟨r,hr,?_⟩
  rw [← recover11 h₁,hm,radial11]
  simp only [ppForm,Matrix.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

theorem radial_wedge_of_flat (hs : SmoothAt (H n) u x)
    (hp : ∀ v, 0 ≤ thetaEntry (levi (H n) u x) v) (ht : RegularFlat (H n) u x) :
    radial11 n u x * ddcu n u x = 0 := by
  by_cases hg : diff (H n) u x = 0
  · rw [radial_critical hg,zero_mul]
  obtain ⟨r,_,hr⟩ := radial_multiple hs hp ht hg
  rw [hr,mul_smul_comm,← sq,radial_nilpotent,smul_zero]

theorem radial_coefficient_iff (hn : 2 ≤ n) (hA : A.PosDef) (hs : SmoothAt (H n) u x)
    (hp : ∀ v, 0 ≤ thetaEntry (levi (H n) u x) v) :
    mixedDensity A (gradientMatrix n u x) (hessianMatrix n u x) = 0 ↔
      RegularFlat (H n) u x := by
  have he := mixed_tangent_iff (g := diff (H n) u x) hn hA hs.real hp
  rw [radial_matrix,hessian_covariant hs] at he
  exact he

end DivisorNeighborhoods.Lecture
