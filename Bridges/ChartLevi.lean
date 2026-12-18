module

public import Bridges.Type11
public import Bridges.Connection

/-!
# Two real (1,1)-forms from a real potential

We use the normalization dᶜ f(v) = −df(iv)/(4π) from v7. The proof of
type (1,1) for ddᶜ f is the symmetry of the real second derivative. The
gradient term is computed with the actual ANNS shuffle product.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Coefficients Connection ANNS.ScalarExteriorProduct Complex
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {f : E → ℝ} {z : E}

def first (g : E →L[ℝ] ℝ) : Piece E 1 := asForm (ofRealCLM.comp g)

/-- The linear operator on cotangent vectors defining dᶜ. -/
def conjugateDiff : (E →L[ℝ] ℝ) →L[ℝ] Piece E 1 :=
  (2 * Real.pi)⁻¹ • (asForm (E := E)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ E ℝ ℂ ofRealCLM).comp
      ((-1 / 2 : ℝ) • (ContinuousLinearMap.compL ℝ E E ℝ).flip (J E)))

theorem conjugateDiff_apply (g : E →L[ℝ] ℝ) (v : E) :
    conjugateDiff g ![v] = ((-g (I • v) / (4 * Real.pi) : ℝ) : ℂ) := by
  change (2 * Real.pi)⁻¹ • (((-1 / 2 : ℝ) * g (I • v) : ℝ) : ℂ) = _
  rw [Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  ring

theorem dc_as_comp (f : E → ℝ) : Connection.dc f = conjugateDiff ∘ fderiv ℝ f := rfl

def radialForm (g : E →L[ℝ] ℝ) : Piece E 2 := wedge (first g) (conjugateDiff g)

variable [FiniteDimensional ℝ E]

theorem radial_apply (g : E →L[ℝ] ℝ) (v w : E) :
    radialForm g ![v,w] =
      (((g w * g (I • v) - g v * g (I • w)) / (4 * Real.pi) : ℝ) : ℂ) := by
  rw [radialForm,wedge_one_one,conjugateDiff_apply,conjugateDiff_apply]
  change (g v : ℂ) * _ - (g w : ℂ) * _ = _
  push_cast
  ring

theorem radial_real (g : E →L[ℝ] ℝ) : Real11 (radialForm g) where
  real _ _ := by rw [radial_apply,ofReal_im]
  invariant v w := by
    rw [radial_apply,radial_apply]
    simp only [smul_smul,I_mul_I,neg_one_smul,map_neg]
    congr 2
    ring

theorem radial_entry (g : E →L[ℝ] ℝ) : thetaEntry (radialForm g) = gradEntry g := by
  funext v
  rw [thetaEntry,radial_apply,Complex.ofReal_re,smul_smul,I_mul_I,neg_one_smul,map_neg,gradEntry]
  ring

omit [FiniteDimensional ℝ E] in
theorem derivative_dc (hf : ContDiffAt ℝ 2 f z) :
    fderiv ℝ (Connection.dc f) z = conjugateDiff.comp (fderiv ℝ (fderiv ℝ f) z) := by
  have hd := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [dc_as_comp, fderiv_comp z (conjugateDiff.differentiableAt) hd,
    ContinuousLinearMap.fderiv]

omit [FiniteDimensional ℝ E] in
theorem ddc_eval (hf : ContDiffAt ℝ 2 f z) (v w : E) :
    Connection.ddc f z ![v,w] =
      (((fderiv ℝ (fderiv ℝ f) z w (I • v) - fderiv ℝ (fderiv ℝ f) z v (I • w)) /
        (4 * Real.pi) : ℝ) : ℂ) := by
  have hr : Fin.removeNth (1 : Fin 2) ![v,w] = ![v] := by
    funext i; fin_cases i; rfl
  rw [ddc_eq_extDeriv,extDeriv,derivative_dc hf, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp [Fin.sum_univ_two, hr, conjugateDiff_apply]
  ring

omit [FiniteDimensional ℝ E] in
theorem ddc_real (hf : ContDiffAt ℝ 2 f z) : Real11 (Connection.ddc f z) where
  real _ _ := by rw [ddc_eval hf,ofReal_im]
  invariant v w := by
    have hs := hf.isSymmSndFDerivAt (by simp)
    rw [ddc_eval hf,ddc_eval hf]
    simp only [smul_smul,I_mul_I,neg_one_smul,map_neg]
    rw [hs (I • w) v,hs (I • v) w]
    ring_nf

end DivisorNeighborhoods.Kahler
