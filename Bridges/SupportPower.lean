module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Length estimate for a step toward the divisor support -/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace

/-- The gradient inequality and the decrease in the squared norm of a
local equation control the length of a step by a difference of powers.
Weighted AM–GM gives the tangent inequality even when the step lands
on the zero set. -/
theorem power_step_bound {x y t c θ g : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) (hc : 0 < c)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hg : 0 ≤ g)
    (hl : c * x ^ θ ≤ g) (hd : t / 2 * g ^ 2 ≤ x - y) :
    t * g ≤ 2 / (c * (1 - θ)) * x ^ (1 - θ) - 2 / (c * (1 - θ)) * y ^ (1 - θ) := by
  have hp : 0 < 1 - θ := sub_pos.mpr hθ.2
  rw [← mul_sub, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc hp)]
  rcases hx.eq_or_lt with h | hx'
  · have hxy : y = x := by
      have hz : 0 ≤ t / 2 * g ^ 2 := by positivity
      linarith
    have hz : g = 0 := by
      by_contra hne
      have hb : 0 < t / 2 * g ^ 2 := mul_pos (half_pos ht) (sq_pos_of_ne_zero hne)
      linarith
    rw [hxy,hz,mul_zero,zero_mul,sub_self,mul_zero]
  have hw : θ + (1 - θ) = 1 := by ring
  have ha := Real.geom_mean_le_arith_mean2_weighted hθ.1.le hp.le hx hy hw
  have he : x ^ θ * x ^ (1 - θ) = x := by
    rw [← Real.rpow_add hx',hw,Real.rpow_one]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hx' θ)
  calc
    x ^ θ * (t * g * (c * (1 - θ))) = t * g * (1 - θ) * (c * x ^ θ) := by ring
    _ ≤ t * g * (1 - θ) * g := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = 2 * ((1 - θ) * (t / 2 * g ^ 2)) := by ring
    _ ≤ 2 * ((1 - θ) * (x - y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hp.le) (by norm_num)
    _ ≤ x ^ θ * (2 * (x ^ (1 - θ) - y ^ (1 - θ))) := by linarith

end DivisorNeighborhoods.Trace
