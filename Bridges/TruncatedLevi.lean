module

public import Bridges.ChartLevi
public import DivisorNeighborhoods.Cutoff

/-!
# The Levi form after the convex truncation in §4

In a fixed chart the chain rule produces the nonnegative rank-one
correction. On the affine tail the entire alternating form is unchanged.
Below the threshold the form vanishes, as required for compact support.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Coefficients Connection Filter Complex
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {z : E} {c : ℝ}

theorem chain₁ {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ (φ ∘ f) z = deriv φ (f z) • fderiv ℝ f z :=
  ((hφ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z hf.hasFDerivAt).fderiv

theorem chain₂ {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hf : ContDiffAt ℝ 2 f z) (v w : E) :
    fderiv ℝ (fderiv ℝ (φ ∘ f)) z v w =
      deriv φ (f z) * fderiv ℝ (fderiv ℝ f) z v w +
      deriv (deriv φ) (f z) * fderiv ℝ f z v * fderiv ℝ f z w := by
  have he : fderiv ℝ (φ ∘ f) =ᶠ[𝓝 z] (deriv φ ∘ f) • fderiv ℝ f := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact chain₁ hφ (hy.differentiableAt (by simp))
  have hd := (contDiff_infty_iff_deriv.mp hφ).2
  have hd' := (hd.differentiable (by simp) _).comp z (hf.differentiableAt (by simp))
  rw [he.fderiv_eq, fderiv_smul hd' ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero),
    chain₁ hd (hf.differentiableAt (by simp))]
  rfl

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

theorem levi_chain {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hf : ContDiffAt ℝ 2 f z) (v : E) :
    thetaEntry (ddc (φ ∘ f) z) v = deriv φ (f z) * thetaEntry (ddc f z) v +
      deriv (deriv φ) (f z) * gradEntry (fderiv ℝ f z) v := by
  have hc : ContDiffAt ℝ 2 (φ ∘ f) z := (hφ.of_le (by simp)).contDiffAt.comp z hf
  rw [thetaEntry,thetaEntry,ddc_eval hc,ddc_eval hf,ofReal_re,ofReal_re,
    chain₂ hφ hf,chain₂ hφ hf,gradEntry]
  simp only [smul_smul,I_mul_I,neg_one_smul,map_neg]
  ring

theorem truncate_semipos (hf : ContDiffAt ℝ 2 f z)
    (hp : ∀ w, 0 ≤ thetaEntry (ddc f z) w) (v : E) :
    0 ≤ thetaEntry (ddc (Cutoff.truncate c ∘ f) z) v := by
  have hd : Monotone (deriv (Cutoff.truncate c)) := by
    rw [Cutoff.deriv_truncate]
    exact fun _ _ h => Real.smoothTransition.monotone (sub_le_sub h le_rfl)
  rw [levi_chain (Cutoff.smooth_truncate c) hf]
  exact add_nonneg (mul_nonneg (Cutoff.monotone_truncate c).deriv_nonneg (hp v))
    (mul_nonneg hd.deriv_nonneg (gradEntry_nonneg _ _))

private theorem same_ddc {g : E → ℝ} (he : fderiv ℝ g =ᶠ[𝓝 z] fderiv ℝ f) :
    ddc g z = ddc f z := by
  have he' : dc g =ᶠ[𝓝 z] dc f := by
    rw [dc_as_comp,dc_as_comp]
    exact he.fun_comp _
  rw [ddc_eq_extDeriv,ddc_eq_extDeriv,he'.extDeriv_eq]

theorem truncate_affine (hf : ContDiffAt ℝ 2 f z) (hc : c+1 < f z) :
    ddc (Cutoff.truncate c ∘ f) z = ddc f z := by
  apply same_ddc
  filter_upwards [hf.eventually (by norm_num), hf.continuousAt.eventually (lt_mem_nhds hc)]
    with y hy hy'
  rw [chain₁ (Cutoff.smooth_truncate c) (hy.differentiableAt (by simp)),Cutoff.deriv_truncate]
  dsimp only
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ f y - c), one_smul]

theorem truncate_zero (hf : ContDiffAt ℝ 2 f z) (hc : f z < c) :
    ddc (Cutoff.truncate c ∘ f) z = 0 := by
  have he : Cutoff.truncate c ∘ f =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [hf.continuousAt.eventually (gt_mem_nhds hc)] with y hy
    exact Cutoff.truncate_zero hy.le
  rw [ddc_congr he]
  apply ext₂
  intro v w
  rw [ddc_eval contDiffAt_const]
  simp

end DivisorNeighborhoods.Kahler
