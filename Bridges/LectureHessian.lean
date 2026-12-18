module

public import Bridges.LectureDegree
public import Bridges.LectureLevi
public import ANNS.ChapterIII.DdcForms

/-!
# The two evaluations of ddᶜ

Express ddᶜ of a real function by the ANNS formula in the algebra on
dz and dbar z. Compare both the value of the differentiable field and
its alternating realization. Only the latter comparison needs the
regularity of f at the point.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent Bidegree OneOne Hypersurface
open Exterior Complex Filter TopologicalSpace
open scoped Matrix ComplexOrder ComplexConjugate TensorProduct ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
variable {n : ℕ} {z : H n} {f : H n → ℝ} {Ω : Opens (H n)}

/-- The normalization of the complex Hessian as a differential form. -/
def complexLevi (f : H n → ℝ) (z : H n) : Alg n :=
  (2 * (Real.pi:ℂ))⁻¹ • ppForm singleRow (Levi.hessian (Hypersurface.lift f) z)

theorem evaluate_ddc (u : Scalar Ω) (hu : u.val = Hypersurface.lift f) (hz : z ∈ Ω) :
    evaluate Ω z (d (direction Ω) (dc (direction Ω) (u ⊗ₜ[ℂ] 1))) = complexLevi f z := by
  rw [ddc_evaluate u hz,hu,complexLevi]

theorem complexLevi_mem (f : H n → ℝ) (z : H n) :
    complexLevi f z ∈ paired n 1 :=
  Submodule.smul_mem _ _ (matrix_mem _)

theorem realize_ddc (hf : ContDiffAt ℝ 2 f z) :
    realize n (complexLevi f z) = put (Connection.ddc f z) := by
  have h := smooth_lift hf
  have hm := Levi.hessian_real h (.of_forall (lift_real f))
  rw [complexLevi,map_smul,realize_matrix (Levi.hessian (Hypersurface.lift f)) z,← map_smul]
  apply congrArg put
  apply Kahler.ext₂
  intro u v
  rw [ContinuousAlternatingMap.smul_apply,smul_eq_mul,NormalCoordinates.form_eval,
    omega_real hm,ddc_agrees hf]
  have he : OneOne.h (Levi.hessian (Hypersurface.lift f) z) u v =
      Hypersurface.form f z u v := (Levi.levi_matrix h u v).symm
  change (2 * (Real.pi:ℂ))⁻¹ * ((-2 * (OneOne.h _ u v).im : ℝ) : ℂ) = _
  rw [he,(form_parts hf u v).2]
  push_cast
  have hπ : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- The transpose in the ANNS convention has no effect on the rank. -/
theorem levi_rank (hf : ContDiffAt ℝ 2 f z) :
    (Levi.hessian (Hypersurface.lift f) z).rank = (Kahler.ddc_real hf).dim := by
  let b := LinearEquiv.refl ℂ (H n)
  have he : Levi.hessian (Hypersurface.lift f) z =
      (Real.pi:ℂ) • ((Kahler.ddc_real hf).matrix b)ᵀ := by
    ext i j
    change Hypersurface.form f z (e i) (e j) = (Real.pi:ℂ) * _
    rw [levi_pair hf,Matrix.transpose_apply]
    simp only [Kahler.Real11.matrix,ANNS.HermitianSignature.formMatrix,
      Module.Basis.coe_ofEquivFun]
    rfl
  rw [he,rank_scale _ Real.pi_ne_zero,Matrix.rank_transpose,Kahler.Real11.matrix_rank]

end DivisorNeighborhoods.Lecture
