module
public import Bridges.DiscCircle

/-!
# Recovering the Laplacian by the mean-value defect

Use the Taylor estimate before going to the limit. In particular no
differentiability of a parameter-dependent integral is needed.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Disc
open ANNS.OneVariable Filter Metric Set Real InnerProductSpace MeasureTheory
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000


variable {f : ℂ → ℝ} {x : ℂ} {r : ℝ} {U : Set ℂ}

theorem average_near (hf : ContDiffAt ℝ 2 f x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |circleAverage f x r - (f x + lap f x / 4 * r^2)| ≤ ε * r^2 := by
  have hs : {y | ContDiffAt ℝ 2 f y} ∈ 𝓝 x := hf.eventually (by simp)
  filter_upwards [small_discs hs,quadratic_error hf he] with r hr herr
  have hi : CircleIntegrable f x r := by
    apply ContinuousOn.circleIntegrable'
    rw [abs_of_pos hr.1]
    exact fun _ hy =>
      (show ContDiffAt ℝ 2 f _ from hr.2 (sphere_subset_closedBall hy)).continuousAt.continuousWithinAt
  have hq : CircleIntegrable (quadratic f x) x r :=
    (show Continuous (quadratic f x) from continuous_iff_continuousAt.mpr fun y =>
      (quadratic_derivative hf y).continuousAt).continuousOn.circleIntegrable'
  let d := ε * r^2
  have hd : CircleIntegrable (fun _ => d) x r := continuous_const.continuousOn.circleIntegrable'
  have hh (y : ℂ) (hy : y ∈ sphere x |r|) : |f y - quadratic f x y| ≤ d := by
    rw [abs_of_pos hr.1] at hy
    exact herr y (sphere_subset_closedBall hy)
  have ha := circleAverage_mono (hq.sub hd) hi (fun y hy => by
    change quadratic f x y - d ≤ f y
    linarith [(abs_le.mp (hh y hy)).1])
  have hb := circleAverage_mono hi (hq.add hd) (fun y hy =>
    sub_le_iff_le_add'.mp (abs_le.mp (hh y hy)).2)
  rw [circleAverage_sub hq hd,quadratic_circle,circleAverage_const] at ha
  rw [circleAverage_add hq hd,quadratic_circle,circleAverage_const] at hb
  rw [abs_le]
  exact ⟨by dsimp [d] at ha; linarith,by dsimp [d] at hb; linarith⟩

theorem defect_limit (hf : ContDiffAt ℝ 2 f x) :
    Tendsto (fun r : ℝ => (circleAverage f x r - f x) / r^2) (𝓝[>] 0) (𝓝 (lap f x / 4)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [average_near hf (half_pos he),self_mem_nhdsWithin] with r hr hr'
  have hp : 0 < r := hr'
  have hd := sq_pos_of_pos hp
  rw [Real.dist_eq,div_sub' hd.ne',abs_div,abs_of_pos hd,div_lt_iff₀ hd]
  rw [sub_sub,mul_comm (r^2) (lap f x / 4)]
  exact hr.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) hd)

/-- The extension of a real-valued function to the codomain of
ANNS Chapter I. -/
def finite (f : ℂ → ℝ) (z : ℂ) : WithBot ℝ := f z

theorem finite_upper (hf : ContinuousOn f U) : UpperSemicontinuousOn (finite f) U := by
  intro x hx a ha
  cases a with
  | bot => exact False.elim (not_lt_bot ha)
  | coe a =>
    have hl : f x < a := WithBot.coe_lt_coe.mp ha
    filter_upwards [(hf x hx).eventually (gt_mem_nhds hl)] with z hz
    exact WithBot.coe_lt_coe.mpr hz

theorem mean (hf : ContinuousOn f U) (hu : SubharmonicOn (finite f) U)
    {c : ℂ} (h : 0 < r ∧ closedBall c r ⊆ U) : f c ≤ circleAverage f c r := by
  have hs := sphere_subset_closedBall.trans h.2
  obtain ⟨b,hb⟩ := (isCompact_sphere c r).bddBelow_image (hf.mono hs)
  have he : circleAverage (clip b (finite f)) c r = circleAverage f c r := by
    apply circleAverage_congr_sphere
    rw [abs_of_pos h.1]
    intro x hx
    rw [clip_coe (show finite f x = ↑(f x) from rfl)]
    exact max_eq_right (hb (mem_image_of_mem _ hx))
  rw [← he]
  exact (le_max_right b (f c)).trans (hu.circle h.1 h.2 b)

theorem finite_iff (ho : IsOpen U) (hf : ContinuousOn f U) :
    SubharmonicOn (finite f) U ↔
      ∀ c ∈ U, ∀ᶠ r in 𝓝[>] (0 : ℝ), f c ≤ circleAverage f c r := by
  constructor
  · intro hu c hc
    exact (small_discs (ho.mem_nhds hc)).mono fun _ h => mean hf hu h
  intro hm
  have ha := finite_upper hf
  refine ⟨ha,?_⟩
  intro c hc
  filter_upwards [small_discs (ho.mem_nhds hc),hm c hc] with r h he
  intro b
  apply WithBot.coe_le_coe.mpr
  have hi := (hf.mono (sphere_subset_closedBall.trans h.2))
  have hi' : CircleIntegrable f c r := by
    apply ContinuousOn.circleIntegrable'
    rwa [abs_of_pos h.1]
  refine he.trans (circleAverage_mono hi'
    (clip_integrable ha h.1.le (sphere_subset_closedBall.trans h.2) b) ?_)
  intro y _
  rw [clip_coe (show finite f y = ↑(f y) from rfl)]
  exact le_max_right _ _

end DivisorNeighborhoods.Disc
