module
public import Bridges.DiscTaylor

/-!
# The circular mean of the second Taylor polynomial

Subtracting a multiple of the squared distance leaves the real
part of a holomorphic polynomial in one variable. This also fixes
the factor 1/4 in front of the Laplacian.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Disc
open ANNS.OneVariable Filter Metric Set Real InnerProductSpace MeasureTheory
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000


variable {f : ℂ → ℝ} {x : ℂ} {r : ℝ}

def lap (f : ℂ → ℝ) (x : ℂ) := second f x 1 1 + second f x Complex.I Complex.I

def poly (f : ℂ → ℝ) (x y : ℂ) : ℂ :=
  let L := fderiv ℝ f x
  let B := second f x
  f x + Complex.mk (L 1) (-(L Complex.I)) * (y-x) +
    Complex.mk ((B 1 1 - B Complex.I Complex.I) / 4)
      (-(B 1 Complex.I + B Complex.I 1) / 4) * (y-x)^2

theorem decompose (f : ℂ → ℝ) (x y : ℂ) :
    quadratic f x y = (poly f x y).re + lap f x / 4 * ‖y-x‖^2 := by
  let z := y-x
  have he : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  have ha (L : ℂ →L[ℝ] ℝ) : L z = z.re * L 1 + z.im * L Complex.I := by
    conv_lhs => rw [he,map_add,map_smul,map_smul]
    rfl
  have hb (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : B z z =
      z.re * (z.re * B 1 1 + z.im * B 1 Complex.I) +
      z.im * (z.re * B Complex.I 1 + z.im * B Complex.I Complex.I) := by
    conv_lhs => arg 1; rw [he,map_add,map_smul,map_smul]
    change z.re * B 1 z + z.im * B Complex.I z = _
    rw [ha,ha]
  change f x + fderiv ℝ f x z + (2:ℝ)⁻¹ * second f x z z =
    (poly f x y).re + lap f x / 4 * ‖z‖^2
  rw [ha,hb,Complex.sq_norm,Complex.normSq_apply]
  simp only [poly,lap,← show z = y-x from rfl,pow_two,Complex.add_re,Complex.ofReal_re,
    Complex.mul_re,Complex.mul_im]
  ring

theorem quadratic_circle (f : ℂ → ℝ) (x : ℂ) (r : ℝ) :
    circleAverage (quadratic f x) x r = f x + lap f x / 4 * r^2 := by
  let g := fun y => (poly f x y).re
  let d := lap f x / 4 * r^2
  have hh : HarmonicOnNhd g (closedBall x |r|) :=
    fun y _ => (show AnalyticAt ℂ (poly f x) y by unfold poly; fun_prop).harmonicAt_re
  have he : EqOn (quadratic f x) (g + fun _ => d) (sphere x |r|) := by
    intro y hy
    rw [decompose,mem_sphere_iff_norm.mp hy,sq_abs]
    rfl
  have h₁ : CircleIntegrable g x r :=
    (hh.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
  have h₂ : CircleIntegrable (fun _ => d) x r := continuous_const.continuousOn.circleIntegrable'
  rw [circleAverage_congr_sphere he,circleAverage_add h₁ h₂,hh.circleAverage_eq,
    circleAverage_const]
  simp [g,poly,d]

end DivisorNeighborhoods.Disc
