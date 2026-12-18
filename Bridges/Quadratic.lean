module

public import Bridges.SectionForm

/-!
# A constant Kähler form and its quadratic potential

On a complex vector space, the normalization of version 7 gives
ddᶜ(π ω(z,iz)) = ω for every constant real (1,1)-form. This verifies
the scale and sign with a nonzero example in every positive dimension.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Coefficients ANNS Complex Matrix
open ANNS.HermitianSignature ANNS.ManifoldExteriorDerivative
open scoped Topology ContDiff Manifold ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

theorem omega_positive (b : E ≃ₗ[ℂ] (ι → ℂ)) : Positive (omega b) where
  real v w := by rw [omega,form_apply b isHermitian_one,ofReal_im]
  invariant v w := by
    rw [omega,form_apply b isHermitian_one,form_apply b isHermitian_one,
      map_smul,map_smul,matrixForm,one_mulVec,star_smul,smul_dotProduct,dotProduct_smul,
      smul_smul,Complex.star_def,conj_I,neg_mul,I_mul_I,neg_neg,one_smul,matrixForm,one_mulVec]
  pos v hv := by
    rw [thetaEntry,omega,form_line b isHermitian_one,ofReal_re]
    exact Matrix.PosDef.one.re_dotProduct_pos (show b v ≠ 0 from (map_ne_zero_iff b b.injective).mpr hv)

namespace Constant

variable (a : Piece E 2)

omit [IsScalarTower ℝ ℂ E] [NormedSpace ℂ E] [FiniteDimensional ℝ E] in
def sectionForm : Section (E := E) (M := E) 2 := fun _ => a

omit [IsScalarTower ℝ ℂ E] [NormedSpace ℂ E] [FiniteDimensional ℝ E] in
theorem chart (x : E) : coordinate (chartAt E x) (sectionForm a) = fun _ => a := by
  funext y
  change a.compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (id : E → E) y) = a
  rw [mfderiv_id]
  rfl

omit [FiniteDimensional ℝ E] [IsScalarTower ℝ ℂ E] in
theorem closed (ha : Positive a) : IsKahlerSection (sectionForm a) where
  smooth x := by rw [chart]; exact contDiffOn_const
  positive x := by rw [chart]; exact ha
  closed x := by
    rw [chart,extDeriv]
    erw [fderiv_const]
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

def B : E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ E ℂ ℝ reCLM).comp
    (((ContinuousLinearMap.compL ℝ E E ℂ).flip (Connection.J E)).comp
      ((Connection.asForm (E := E)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        a.curryLeft))

omit [FiniteDimensional ℝ E] in
theorem B_apply (v w : E) : B a v w = (a ![v,I • w]).re := by
  change (a (Fin.cons v (fun _ : Fin 1 => I • w))).re = _
  congr 2
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] in
theorem B_symm (h : Real11 a) (v w : E) : B a v w = B a w v := by
  rw [B_apply,B_apply,h.right_I v w,flip a w (I • v),neg_neg]

def potential (z : E) : ℝ := Real.pi * B a z z

omit [FiniteDimensional ℝ E] in
theorem smooth : ContDiff ℝ ∞ (potential a) :=
  contDiff_const.mul ((B a).contDiff.clm_apply contDiff_id)

omit [FiniteDimensional ℝ E] in
theorem derivative (h : Real11 a) :
    fderiv ℝ (potential a) = ⇑((2 * Real.pi) • B a) := by
  funext x
  have he := (((B a).hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)).const_smul Real.pi
  change fderiv ℝ (Real.pi • (fun z => B a z z)) x = _
  erw [he.fderiv]
  ext v
  change Real.pi * (B a x v + B a v x) = 2 * Real.pi * B a x v
  rw [B_symm a h v x]
  ring

omit [FiniteDimensional ℝ E] in
theorem ddc (h : Real11 a) (x : E) : levi E (potential a) x = a := by
  change Connection.ddc (potential a) x = a
  apply ext₂
  intro v w
  rw [ddc_eval ((smooth a).of_le (by simp)).contDiffAt,derivative a h,ContinuousLinearMap.fderiv]
  change Complex.ofReal ((2 * Real.pi * B a w (I • v) - 2 * Real.pi * B a v (I • w)) /
    (4 * Real.pi)) = a ![v,w]
  rw [B_symm a h w (I • v),B_symm a h v (I • w),B_apply,B_apply,
    h.invariant w v,h.invariant v w,flip a v w,Complex.neg_re]
  apply Complex.ext
  · rw [ofReal_re]
    field_simp
    ring
  · rw [ofReal_im,h.real]

end Constant
end DivisorNeighborhoods.Kahler
