module
public import ANNS.ChapterI.SubmeanPolar
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Test for smooth subharmonicity using small circles

Pointwise second-order expansion with a uniform remainder on a small
closed ball. The gradient of the remainder is controlled by the
differentiability of the first derivative at the center.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Disc
open ANNS.OneVariable Filter Metric Set Real
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}

def second (f : E → ℝ) (x : E) := fderiv ℝ (fderiv ℝ f) x

def quadratic (f : E → ℝ) (x y : E) :=
  f x + fderiv ℝ f x (y-x) + (2 : ℝ)⁻¹ * second f x (y-x) (y-x)

theorem quadratic_derivative (hf : ContDiffAt ℝ 2 f x) (y : E) :
    HasFDerivAt (quadratic f x) (fderiv ℝ f x + second f x (y-x)) y := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x
  have hl := ((fderiv ℝ f x).hasFDerivAt.comp y h).const_add (f x)
  have hq := (((second f x).hasFDerivAt.comp y h).clm_apply h).const_mul ((2 : ℝ)⁻¹)
  convert hl.add hq using 1
  · rfl
  ext v
  change fderiv ℝ f x v + second f x (y-x) v =
    fderiv ℝ f x v + (2 : ℝ)⁻¹ * (second f x (y-x) v + second f x v (y-x))
  unfold second
  rw [(hf.isSymmSndFDerivAt (by simp)).eq v (y-x)]
  ring

/-- The error is uniform in the direction of the displacement. -/
theorem quadratic_error (hf : ContDiffAt ℝ 2 f x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y ∈ closedBall x r, |f y - quadratic f x y| ≤ ε * r^2 := by
  have hd := ((hf.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have he' := hd.isLittleO.def he
  let R := f - quadratic f x
  have hr : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ R y ∧ ‖fderiv ℝ R y‖ ≤ ε * ‖y-x‖ := by
    filter_upwards [hf.eventually (by simp),he'] with y hy hy'
    have h := (hy.differentiableAt (by simp)).hasFDerivAt.sub (quadratic_derivative hf y)
    refine ⟨h.differentiableAt,?_⟩
    rw [show fderiv ℝ R y = _ from h.fderiv,← sub_sub]
    exact hy'
  obtain ⟨a,ha,hb⟩ := Metric.mem_nhds_iff.mp hr
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with r hp hlt
  have hp' : 0 < r := hp
  intro y hy
  have hsub := (closedBall_subset_ball hlt).trans hb
  have bd (z : E) (hz : z ∈ closedBall x r) : ‖fderiv ℝ R z‖ ≤ ε * r :=
    (hsub hz).2.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz) he.le)
  have hi := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hsub hz).1) bd (mem_closedBall_self hp'.le) hy
  have hz : R x = 0 := by simp [R,quadratic]
  rw [hz,sub_zero,Real.norm_eq_abs] at hi
  rw [sq,← mul_assoc]
  exact hi.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hy) (by positivity))

end DivisorNeighborhoods.Disc
