module

public import Bridges.SupportPower
public import ANNS.ChapterIII.GradientGraphTheorem
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # A local descent step at a zero of a real analytic function

A Lipschitz estimate for the differential bounds the remainder along
one segment. Formula (164) of ANNS III.2.57 then controls its length
by the decrease of a continuous function vanishing on the same set.
-/

@[expose] public section
noncomputable section

namespace DivisorNeighborhoods.Trace
open Filter Set
open scoped Topology NNReal RealInnerProductSpace
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {a : E} {f : E → ℝ}

private theorem descent_decrease {K : ℝ≥0} {s : Set E} (hl : LipschitzOnWith K (fderiv ℝ f) s)
    {t : ℝ} (ht : 0 < t) (htK : (K : ℝ) * t ≤ 1 / 2) (x : E)
    (hs : segment ℝ x (x - t • gradient f x) ⊆ s)
    (hd : ∀ z ∈ segment ℝ x (x - t • gradient f x), DifferentiableAt ℝ f z) :
    t / 2 * ‖gradient f x‖ ^ 2 ≤ f x - f (x - t • gradient f x) := by
  let y := x - t • gradient f x
  have hc : segment ℝ x y ⊆ Metric.closedBall x ‖y - x‖ :=
    (convex_closedBall _ _).segment_subset (Metric.mem_closedBall_self (norm_nonneg _))
      (Metric.mem_closedBall.mpr (dist_eq_norm y x).le)
  have hb (z) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ (K : ℝ) * ‖y - x‖ := by
    apply (hl.norm_sub_le (hs hz) (hs (left_mem_segment _ _ _))).trans
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp (hc hz)) K.coe_nonneg
  have he := (convex_segment (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_fderiv_le' hd hb
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  have hdif : y - x = -(t • gradient f x) := sub_sub_cancel_left _ _
  rw [hdif,map_neg,map_smul,smul_eq_mul,← inner_gradient_left,real_inner_self_eq_norm_sq,
    norm_neg,norm_smul,Real.norm_of_nonneg ht.le,Real.norm_eq_abs] at he
  have hu : (K : ℝ) * (t * ‖gradient f x‖) * (t * ‖gradient f x‖)
      ≤ 1 / 2 * (t * ‖gradient f x‖ ^ 2) := by
    convert mul_le_mul_of_nonneg_right htK (show 0 ≤ t * ‖gradient f x‖ ^ 2 by positivity)
      using 1
    ring
  change _ ≤ f x - f y
  linarith only [(le_abs_self _).trans (he.trans hu)]

private theorem local_step (hf : AnalyticAt ℝ f a) (ha : f a = 0) (hn : ∀ x, 0 ≤ f x)
    {c θ : ℝ} (hc : 0 < c) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hl : ∀ᶠ x in 𝓝 a, c * f x ^ θ ≤ ‖fderiv ℝ f x‖) :
    ∃ (T : E → E) (φ : E → ℝ), (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x = 0 ↔ f x = 0) ∧
      ∀ᶠ x in 𝓝 a, ContinuousAt T x ∧ ContinuousAt φ x ∧
        dist x (T x) ≤ φ x - φ (T x) ∧ (T x = x → f x = 0) := by
  obtain ⟨K,s,hs,hK⟩ := hf.fderiv.hasStrictFDerivAt.exists_lipschitzOnWith
  let t := 1 / (2 * ((K : ℝ) + 1))
  have ht : 0 < t := by
    unfold t
    positivity
  have htK : (K : ℝ) * t ≤ 1 / 2 := by
    unfold t
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  let T (x : E) := x - t • gradient f x
  have hT (x : E) (hx : AnalyticAt ℝ f x) : ContinuousAt T x := by
    have hg : ContinuousAt (gradient f) x :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp hx.fderiv.continuousAt
    exact continuousAt_id.sub (continuousAt_const.smul hg)
  have hmin : IsLocalMin f a := Eventually.of_forall fun x => ha.le.trans (hn x)
  have hTa : T a = a := by simp [T,gradient,hmin.fderiv_eq_zero]
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hf.eventually_analyticAt)
  have ha' : ∀ᶠ x in 𝓝 a, T x ∈ Metric.ball a r := by
    apply (hT a hf).eventually
    rw [hTa]
    exact Metric.ball_mem_nhds _ hr
  have hpos : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hscale : 0 < 2 / (c * (1 - θ)) := by positivity
  refine ⟨T,fun x => 2 / (c * (1 - θ)) * f x ^ (1 - θ),?_,?_,?_⟩
  · exact fun x => mul_nonneg hscale.le (Real.rpow_nonneg (hn x) _)
  · intro x
    rw [mul_eq_zero,or_iff_right hscale.ne',Real.rpow_eq_zero (hn x) hpos.ne']
  filter_upwards [Metric.ball_mem_nhds a hr,ha',hl] with x hx hy hg
  have hfx : AnalyticAt ℝ f x := (hr' hx).2
  have seg := (convex_ball a r).segment_subset hx hy
  have hd := descent_decrease hK ht htK x (fun _ hz => (hr' (seg hz)).1)
    (fun _ hz => (show AnalyticAt ℝ f _ from (hr' (seg hz)).2).differentiableAt)
  have hgn : ‖gradient f x‖ = ‖fderiv ℝ f x‖ :=
    (InnerProductSpace.toDual ℝ E).symm.norm_map _
  rw [← hgn] at hg
  refine ⟨hT x hfx,continuousAt_const.mul (hfx.continuousAt.rpow_const (.inr hpos.le)),?_,?_⟩
  · have hdist : dist x (T x) = t * ‖gradient f x‖ := by
      unfold T
      rw [dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_of_nonneg ht.le]
    rw [hdist]
    exact power_step_bound (hn x) (hn (T x)) ht hc hθ (norm_nonneg _) hg hd
  · intro he
    have hz : gradient f x = 0 :=
      (smul_eq_zero.mp (sub_eq_self.mp he)).resolve_left ht.ne'
    rw [hz,norm_zero] at hg
    by_contra hne
    exact (mul_pos hc (Real.rpow_pos_of_pos (lt_of_le_of_ne (hn x) (Ne.symm hne)) θ)).not_ge hg

/-- At a zero of a nonnegative real analytic function, take one gradient
step of sufficiently small fixed size. Locally the only fixed points are
zeros and the lengths telescope under iteration. -/
theorem analytic_descent_step (hf : AnalyticAt ℝ f a) (ha : f a = 0) (hn : ∀ x, 0 ≤ f x) :
    ∃ (T : E → E) (φ : E → ℝ), (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x = 0 ↔ f x = 0) ∧
      ∀ᶠ x in 𝓝 a, ContinuousAt T x ∧ ContinuousAt φ x ∧
        dist x (T x) ≤ φ x - φ (T x) ∧ (T x = x → f x = 0) := by
  obtain ⟨U,ho,hu,_,c,hc,θ,hθ,hl⟩ :=
    ANNS.ChapterIII.GradientGraph.formula_164 (univ_mem : univ ∈ 𝓝 a) hf
  apply local_step hf ha hn hc hθ
  filter_upwards [ho.mem_nhds hu] with x hx
  simpa only [ha,sub_zero,abs_of_nonneg (hn x)] using hl x hx

end DivisorNeighborhoods.Trace
