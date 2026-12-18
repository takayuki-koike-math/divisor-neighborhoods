module

public import Bridges.EdgeRadial

/-!
# The real coefficients used before and after integration by parts

First identify the actual coefficient, including its reality, then test
the lower-degree product by wedging against the metric.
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


variable {v w : Alg n}

theorem real_mixed_form (hn : 2 ≤ n) (ha : A.PosDef)
    (hv : ofType 1 1 v) (hr : barAlg n v = v) (hw : ofType 1 1 w) (hs : barAlg n w = w) :
    v * w * ppForm singleRow A ^ (n-2) =
      (mixedDensity A (matrix11 v) (matrix11 w) : ℂ) • riemannianVolume A := by
  have he := Pencil.mixed A (relativeMatrix A v) (relativeMatrix A w) hn
  rw [form_relative ha hv,form_relative ha hw,Matrix.trace_mul_comm,
    ← riemannianVolume_eq ha] at he
  have ht := trace_pair hn ha hw hs hv hr
  unfold mixedDensity traceProduct
  change _ = (((((n-2).factorial : ℂ) * ((relativeMatrix A v).trace * (relativeMatrix A w).trace -
    (relativeMatrix A v * relativeMatrix A w).trace)).re : ℝ) : ℂ) • _
  rw [he,ht,← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re]

theorem real_trace_form (hn : 1 ≤ n) (ha : A.PosDef)
    (hv : ofType 1 1 v) (hr : barAlg n v = v) :
    v * ppForm singleRow A ^ (n-1) =
      (traceDensity A (matrix11 v) : ℂ) • riemannianVolume A := by
  have he := Pencil.trace A (relativeMatrix A v) hn
  rw [form_relative ha hv,← riemannianVolume_eq ha] at he
  change _ = (((((n-1).factorial : ℂ) * (relativeMatrix A v).trace).re : ℝ) : ℂ) • _
  rw [he,trace_contraction hn ha hv hr,← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re]

open Coefficients
variable {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X] {u : X → ℝ} {x : X}

theorem radial_real_form (u : X → ℝ) (x : X) : barAlg n (radial11 n u x) = radial11 n u x := by
  rw [radial11,formula_95_real]
  exact (show gradientMatrix n u x = _ from (radial_matrix _).symm) ▸
    covariant_hermitian (radial_real (diff (H n) u x))

theorem hessian_read (u : X → ℝ) (x : X) :
    matrix11 (ddcu n u x) = hessianMatrix n u x := levi_matrix _ _

theorem real_ddcu (hs : SmoothAt (H n) u x) : barAlg n (ddcu n u x) = ddcu n u x := by
  have hv : ofType 1 1 (ddcu n u x) := ofType_iff.mpr (complexLevi_mem _ _)
  rw [← recover11 hv,formula_95_real,hessian_read,← hessian_covariant hs]
  exact covariant_hermitian hs.real

theorem radial_top (hn : 2 ≤ n) (ha : A.PosDef) (hs : SmoothAt (H n) u x) :
    radial11 n u x * ddcu n u x * ppForm singleRow A ^ (n-2) =
      (mixedDensity A (gradientMatrix n u x) (hessianMatrix n u x) : ℂ) •
        riemannianVolume A := by
  have hv : ofType 1 1 (ddcu n u x) := ofType_iff.mpr (complexLevi_mem _ _)
  rw [real_mixed_form hn ha (radial_type u x) (radial_real_form u x) hv (real_ddcu hs),
    hessian_read,radial11,matrix11_form]

theorem radial_test_iff (hn : 2 ≤ n) (ha : A.PosDef) (hs : SmoothAt (H n) u x)
    (hp : ∀ v, 0 ≤ thetaEntry (levi (H n) u x) v) :
    radial11 n u x * ddcu n u x * ppForm singleRow A ^ (n-2) = 0 ↔
      RegularFlat (H n) u x := by
  rw [← radial_coefficient_iff hn ha hs hp]
  constructor
  · intro he
    have ht := volume_unique ha (radial_top hn ha hs)
      (he.trans (zero_smul ℂ (riemannianVolume A)).symm)
    exact Complex.ofReal_eq_zero.mp ht
  intro h
  rw [radial_top hn ha hs,h,Complex.ofReal_zero,zero_smul]

theorem radial_zero_iff (hn : 2 ≤ n) (hs : SmoothAt (H n) u x)
    (hp : ∀ v, 0 ≤ thetaEntry (levi (H n) u x) v) :
    radial11 n u x * ddcu n u x = 0 ↔ RegularFlat (H n) u x := by
  refine ⟨fun he => ?_,radial_wedge_of_flat hs hp⟩
  apply (radial_test_iff hn (Matrix.PosDef.one (n := Fin n) (R := ℂ)) hs hp).mp
  rw [he,zero_mul]

end DivisorNeighborhoods.Lecture
