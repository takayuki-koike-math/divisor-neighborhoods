module

public import Bridges.TraceGTLoadV7

/-!
# Uniform bound for the gradients of tangential differences in Lemma 2.3

Integrate the pointwise coercivity estimate over the inner ball. The
error from the weak equation tends to zero for each fixed displacement,
while the bounds for the two lower order terms hold uniformly in it.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Divergence _root_.Metric
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {r : ℕ} {i : Fin (r+1)} {p : Box r} {R : ℝ}
    {A : Fin (r+1) → Fin (r+1) → Box r → ℝ} {g : Box r → ℝ}
    {v : ℕ → Box r → ℝ} {u : Box r → ℝ} {h : Box r} {η : Box r → ℝ}

local notation "B" => Metric.ball p R
local notation "M" => Metric.ball p (R/2)
local notation "K" => Metric.closedBall p (R/2)

private theorem int_ball {f : Box r → ℝ} (hf : ContinuousOn f (closedBall p R)) :
    IntegrableOn f B volume :=
  (hf.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

private theorem step_mem (hh : ‖h‖ < R/4) {z : Box r} (hz : z ∈ K) : z+h ∈ B := by
  rw [mem_closedBall] at hz
  rw [mem_ball]
  refine lt_of_le_of_lt (dist_triangle (z+h) z p) ?_
  rw [dist_comm (z+h) z,dist_self_add_right]
  linarith [norm_nonneg h]

private theorem continuous_forward {f : Box r → ℝ} (hf : ContinuousOn f B)
    (hh : ‖h‖ < R/4) : ContinuousOn (forward h f) K := by
  have hs : K ⊆ B := closedBall_subset_ball (by linarith [norm_nonneg h])
  have hc : ContinuousOn (fun z => f (z+h)) K :=
    hf.comp (continuous_id.add continuous_const).continuousOn (fun _ hz => step_mem hh hz)
  exact (hc.sub (hf.mono hs)).div_const _

private theorem integral_bound {E F D V : Box r → ℝ} {c C : ℝ}
    (he : IntegrableOn E M volume) (hf : IntegrableOn F M volume)
    (hd : IntegrableOn D M volume)
    (hv : IntegrableOn V M volume)
    (h : ∀ z ∈ M, c * E z ≤ F z + C * (1 + D z + V z)) :
    c * (∫ z in M, E z) ≤ (∫ z in M, F z) +
      C * (volume.real M + (∫ z in M, D z) + (∫ z in M, V z)) := by
  have h₁ : IntegrableOn (fun _ => (1 : ℝ)) M volume := int_ball continuousOn_const
  have hd' : IntegrableOn (fun z => 1 + D z) M volume := h₁.add hd
  have hrest : IntegrableOn (fun z => 1 + D z + V z) M volume := hd'.add hv
  have hi := setIntegral_mono_on (he.const_mul c)
    (hf.add (hrest.const_mul C)) measurableSet_ball h
  change (∫ z in M, c * E z) ≤ ∫ z in M, F z + C * (1 + D z + V z) at hi
  rw [integral_const_mul,integral_add hf (hrest.const_mul C),
    integral_const_mul,integral_add hd' hv,integral_add h₁ hd,
    setIntegral_const,smul_eq_mul,mul_one] at hi
  exact hi

variable (H : HalfBallProblem i p R A g v u)
include H

private theorem integrals (hη : ContDiff ℝ ∞ η) (hh : ‖h‖ < R/4) (a : ℕ) :
    IntegrableOn (fun z => η z ^ 2 * ‖fderiv ℝ (forward h (v a)) z‖ ^ 2) M volume ∧
    IntegrableOn (fun z => ∑ k, forward h (fun y => ∑ j, A j k y * partialR j (v a) y) z *
      partialR k (weightedDifference h η (v a)) z) M volume ∧
    IntegrableOn (fun z => (forward h (v a) z)^2) M volume ∧
    IntegrableOn (fun z => ‖fderiv ℝ (v a) z‖^2) B volume := by
  have hs : K ⊆ B := closedBall_subset_ball (by linarith [H.radius])
  have hd : ContinuousOn (fderiv ℝ (v a)) (closedBall p R) :=
    fun z hz => ((H.smooth a z hz).continuousAt_fderiv (by simp)).continuousWithinAt
  have ht (z) (hz : z ∈ K) : ContDiffAt ℝ ∞ (forward h (v a)) z := by
    have hv := H.smooth a z (ball_subset_closedBall (hs hz))
    have hv' := H.smooth a _ (ball_subset_closedBall (step_mem hh hz))
    have hv'' : ContDiffAt ℝ ∞ (fun y => v a (y+h)) z :=
      hv'.comp z (contDiffAt_id.add contDiffAt_const)
    exact (hv''.sub hv).div_const _
  have hw (z) (hz : z ∈ K) : ContDiffAt ℝ ∞ (weightedDifference h η (v a)) z :=
    (hη.contDiffAt.pow 2).mul (ht z hz)
  have hc : ContinuousOn (forward h (v a)) K :=
    fun z hz => (ht z hz).continuousAt.continuousWithinAt
  refine ⟨int_ball ((hη.continuous.continuousOn.pow 2).mul ?_),int_ball ?_,
    int_ball (hc.pow 2),
    int_ball (hd.norm.pow 2)⟩
  · exact fun z hz => (((ht z hz).continuousAt_fderiv (by simp)).norm.pow 2).continuousWithinAt
  · apply continuousOn_finsetSum
    intro k _
    refine (continuous_forward ?_ hh).mul ?_
    · apply continuousOn_finsetSum
      intro j _
      exact (H.coeff j k).continuousOn.mul
        ((hd.mono ball_subset_closedBall).clm_apply continuousOn_const)
    · exact fun z hz => (((hw z hz).continuousAt_fderiv (by simp)).clm_apply
        continuousAt_const).continuousWithinAt

/-- The constant is independent of the step and of the approximant.
Only the start of the final tail can depend on the tangential step. -/
theorem tangential_bound (hη : ContDiff ℝ ∞ η) (hsupp : tsupport η ⊆ M)
    (diag : ∀ h : Box r, h i = 0 → 0 < ‖h‖ → ‖h‖ < R/4 →
      Tendsto (fun a => (∫ z in M, ∑ k,
        forward h (fun y => ∑ j, A j k y * partialR j (v a) y) z *
          partialR k (weightedDifference h η (v a)) z) +
        (∫ z in B, g z * tangentialTest h η (v a) z)) atTop (𝓝 0)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ h : Box r, h i = 0 → 0 < ‖h‖ → ‖h‖ < R/4 →
      ∀ᶠ a in atTop, (∫ z in M, η z ^ 2 * ‖fderiv ℝ (forward h (v a)) z‖ ^ 2) ≤ L := by
  obtain ⟨c,hc,C,hC,hest⟩ := H.coercive hη
  obtain ⟨D,hD,hbound⟩ := H.uniform_shift_bound
  have hm : 0 ≤ volume.real M := measureReal_nonneg
  obtain ⟨L,hL,K₀,hload⟩ := H.load_bound hη hsupp (half_pos hc)
  refine ⟨(1 + C * (volume.real M + D + D) + L * D + |K₀|) / (c/2),by positivity,?_⟩
  intro h ht hh hR
  filter_upwards [(diag h ht hh hR).eventually (gt_mem_nhds zero_lt_one)] with a ha
  obtain ⟨he,hf,hd,hv⟩ := H.integrals hη hR a
  have hs : M ⊆ B := ball_subset_ball (by linarith [H.radius])
  have hV : (∫ z in M, ‖fderiv ℝ (v a) z‖^2) ≤ D :=
    (setIntegral_mono_set hv (Eventually.of_forall fun z => sq_nonneg _)
      (Eventually.of_forall fun _ => @hs _)).trans (hbound a).1
  have h₁ := integral_bound (c := c) (C := C) he hf hd (hv.mono_set hs) (fun z hz => by
    rw [← mul_assoc]
    exact hest h hh hR a z hz)
  have h₂ := hload h ht hR a he hd
  have h₃ := mul_le_mul_of_nonneg_left ((hbound a).2 h hR) hL
  have h₄ := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (le_refl (volume.real M)) ((hbound a).2 h hR)) hV) hC
  rw [le_div_iff₀ (half_pos hc)]
  linarith only [h₁,h₂,h₃,h₄,ha.le,le_abs_self K₀]

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
