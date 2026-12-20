module

public import Bridges.Normalized.FamilyApplication
public import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# Inverting the transverse coordinate for the tubes in §3

Use the branch that fixes zero. Rationalizing the expression avoids
division by the quadratic coefficient, which can vanish on a sheet.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open scoped ContDiff Topology

def root (c y : ℂ) : ℂ := 2*y/(1+Complex.sqrt (1+4*c*y))

variable {c y : ℂ}

private theorem arg_mem (hc : ‖c‖ ≤ 2) (hy : ‖y‖ ≤ 1/16) :
    1 + 4*c*y ∈ Complex.slitPlane := by
  have h : ‖(4:ℂ)*c*y‖ ≤ 4*2*(1/16) := by
    rw [norm_mul,norm_mul,Complex.norm_ofNat]
    gcongr
  left
  rw [Complex.add_re,Complex.one_re]
  linarith [neg_le_abs ((4:ℂ)*c*y).re,Complex.abs_re_le_norm ((4:ℂ)*c*y)]

private theorem denom (z : ℂ) : 1 ≤ ‖1 + Complex.sqrt z‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.add_re,Complex.one_re,Complex.sqrt,Complex.cpow_inv_two_re]
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

private theorem branch (hc : ‖c‖ ≤ 2) (hy : ‖y‖ ≤ 1/16) :
    1 + 4*c*y ∈ Complex.slitPlane ∧ 1 ≤ ‖1 + Complex.sqrt (1+4*c*y)‖ :=
  ⟨arg_mem hc hy,denom _⟩

theorem root_smooth (hc : ‖c‖ ≤ 2) (hy : ‖y‖ ≤ 1/16) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => root q.1 q.2) (c,y) := by
  obtain ⟨hz,hb⟩ := branch hc hy
  have ha := Complex.differentiableOn_sqrt.analyticAt
    (Complex.isOpen_slitPlane.mem_nhds hz)
  have hi : ContDiffAt ℂ ∞ (fun q : ℂ × ℂ => 1 + 4*q.1*q.2) (c,y) := by fun_prop
  have hs := ha.contDiffAt.comp (c,y) (f := fun q : ℂ × ℂ => 1 + 4*q.1*q.2) hi
  have hn : ContDiffAt ℂ ∞ (fun q : ℂ × ℂ => 2*q.2) (c,y) := by fun_prop
  exact (hn.div (contDiffAt_const.add hs)
    (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hb))).restrict_scalars ℝ

theorem root_mem (hc : ‖c‖ ≤ 2) (hy : ‖y‖ ≤ 1/16) : root c y ∈ disc := by
  have hb := (branch hc hy).2
  simp only [disc,Metric.mem_ball,dist_zero_right,root,norm_div,norm_mul,Complex.norm_two]
  apply (div_lt_iff₀ (lt_of_lt_of_le zero_lt_one hb)).mpr
  linarith

theorem root_right (hc : ‖c‖ ≤ 2) (hy : ‖y‖ ≤ 1/16) :
    root c y + c * (root c y)^2 = y := by
  let b := 1 + Complex.sqrt (1+4*c*y)
  have hb : b ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (branch hc hy).2)
  have h : Complex.sqrt (1+4*c*y)^2 = 1+4*c*y :=
    Complex.cpow_ofNat_inv_pow _ 2
  change 2*y/b + c * (2*y/b)^2 = y
  field_simp
  unfold b
  linear_combination -y*h

theorem quad_inj (hc : ‖c‖ ≤ 2) : Set.InjOn (fun w : ℂ => w + c*w^2) disc := by
  intro u hu v hv h
  simp only [disc,Metric.mem_ball,dist_zero_right] at hu hv
  have hsmall : ‖c*(u+v)‖ < 1 := by
    rw [norm_mul]
    have hsum : ‖u+v‖ < 1/2 := by linarith [norm_add_le u v]
    linarith [mul_le_mul_of_nonneg_right hc (norm_nonneg (u+v))]
  have hn : 1 + c*(u+v) ≠ 0 := by
    intro e
    rw [eq_neg_of_add_eq_zero_right e,norm_neg,norm_one] at hsmall
    exact lt_irrefl _ hsmall
  have he : (u-v)*(1+c*(u+v)) = 0 := by
    rw [show (u-v)*(1+c*(u+v)) = (u+c*u^2)-(v+c*v^2) by ring]
    exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)

end DivisorNeighborhoods.Gamma.Family.Tubes
