module

public import Bridges.TraceGTProblemV7

/-!
# Tangential difference tests in the half-ball of Lemma 2.3

A translation along the face preserves the zero boundary condition of
each approximant. The cutoff leaves room for both translations. This
gives an admissible compact test before passing to the weak limit.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

local notation "Box" => ANNS.BoxFormStokes.Model

variable {r : ℕ} {i : Fin (r+1)} {p : Box r} {R : ℝ}
    {A : Fin (r+1) → Fin (r+1) → Box r → ℝ} {g : Box r → ℝ}
    {v : ℕ → Box r → ℝ} {u : Box r → ℝ}

def forward (h : Box r) (f : Box r → ℝ) (z : Box r) : ℝ :=
  (f (z + h) - f z) / ‖h‖

def backward (h : Box r) (f : Box r → ℝ) (z : Box r) : ℝ :=
  (f z - f (z - h)) / ‖h‖

def weightedDifference (h : Box r) (η f : Box r → ℝ) (z : Box r) : ℝ :=
  η z ^ 2 * forward h f z

/-- The negative backward difference of the localized forward difference. -/
def tangentialTest (h : Box r) (η f : Box r → ℝ) : Box r → ℝ :=
  -(backward h (weightedDifference h η f))

variable (H : HalfBallProblem i p R A g v u)
    {h : Box r} (ht : h i = 0) (hh : ‖h‖ < R/4)
    {η : Box r → ℝ} (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Metric.ball p (R/2))

private theorem shift_inside {z : Box r} (hz : z ∈ Metric.ball p (R/2))
    (hh : ‖h‖ < R/4) : z + h ∈ Metric.ball p R := by
  rw [Metric.mem_ball] at hz ⊢
  apply lt_of_le_of_lt (dist_triangle (z + h) z p)
  rw [dist_comm (z + h) z,dist_self_add_right]
  linarith [norm_nonneg h]

include H hh hη hs in
theorem weighted_smooth (a : ℕ) : ContDiff ℝ ∞ (weightedDifference h η (v a)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hmem : z ∈ tsupport η
  · have hz := hs hmem
    have hz' := shift_inside hz hh
    have hy := Metric.ball_subset_ball (show R/2 ≤ R by linarith [H.radius]) hz
    have hf := H.smooth a _ (Metric.ball_subset_closedBall hy)
    have hF := H.smooth a _ (Metric.ball_subset_closedBall hz')
    have hc : ContDiffAt ℝ ∞ (fun y => v a (y+h)) z :=
      hF.comp z (contDiffAt_id.add contDiffAt_const)
    exact ((hη.contDiffAt (x := z)).pow 2).mul ((hc.sub hf).div_const _)
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hmem] with y hy
    change η y = 0 at hy
    simp [weightedDifference,hy]

include H ht hh hs in
/-- In particular, the support misses the face even if the cutoff
does not vanish there. -/
theorem weighted_support (a : ℕ) :
    tsupport (weightedDifference h η (v a)) ⊆ Metric.ball p (R/2) ∩ {z | 0 < z i} := by
  intro z hz
  have hmem : z ∈ tsupport η := by
    by_contra hneg
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hneg] with y hy
    change η y = 0 at hy
    simp [weightedDifference,hy]
  have hball := hs hmem
  refine ⟨hball,?_⟩
  change 0 < z i
  by_contra! hi
  have hy := Metric.ball_subset_ball (show R/2 ≤ R by linarith [H.radius]) hball
  have hshift : (z+h) i ≤ 0 := by simpa only [Pi.add_apply,ht,add_zero] using hi
  have hz' := H.zero a _ (shift_inside hball hh) hshift
  have hc : Tendsto (fun y => y+h) (𝓝 z) (𝓝 (z+h)) :=
    (continuous_id.add continuous_const).continuousAt.tendsto
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
  filter_upwards [H.zero a z hy hi,hz'.comp_tendsto hc] with y hy hy'
  change v a y = 0 at hy
  change v a (y+h) = 0 at hy'
  simp [weightedDifference,forward,hy,hy']

include H ht hh hη hs in
theorem tangential_admissible (a : ℕ) :
    ContDiff ℝ ∞ (tangentialTest h η (v a)) ∧
    tsupport (tangentialTest h η (v a)) ⊆ Metric.ball p R ∩ {z | 0 < z i} ∧
    HasCompactSupport (tangentialTest h η (v a)) := by
  let w := weightedDifference h η (v a)
  have hw : ContDiff ℝ ∞ w := H.weighted_smooth hh hη hs a
  have hw' : ContDiff ℝ ∞ (fun z => w (z-h)) := hw.comp (contDiff_id.sub contDiff_const)
  have hs' := H.weighted_support ht hh hs a
  have hsub : tsupport (tangentialTest h η (v a)) ⊆ Metric.ball p R ∩ {z | 0 < z i} := by
    intro z hz
    have hmem : z ∈ tsupport w ∨ z-h ∈ tsupport w := by
      by_contra! hn
      have hc : Tendsto (fun y => y-h) (𝓝 z) (𝓝 (z-h)) :=
        (continuous_id.sub continuous_const).continuousAt.tendsto
      refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn.1,
        (notMem_tsupport_iff_eventuallyEq.mp hn.2).comp_tendsto hc] with y hy hy'
      change w y = 0 at hy
      change w (y-h) = 0 at hy'
      change -((w y - w (y-h)) / ‖h‖) = 0
      simp [hy,hy']
    rcases hmem with hz' | hz'
    · obtain ⟨hb,hi⟩ := hs' hz'
      exact ⟨Metric.ball_subset_ball (by linarith [H.radius] : R/2 ≤ R) hb,hi⟩
    · obtain ⟨hb,hi⟩ := hs' hz'
      change 0 < (z-h) i at hi
      exact ⟨by simpa only [sub_add_cancel] using shift_inside hb hh,
        by simpa only [mem_ofPred_eq,Pi.sub_apply,ht,sub_zero] using hi⟩
  exact ⟨((hw.sub hw').div_const ‖h‖).neg,hsub,
    (isCompact_closedBall p R).of_isClosed_subset (isClosed_tsupport _)
      (hsub.trans (inter_subset_left.trans Metric.ball_subset_closedBall))⟩

include H ht hh hη hs in
/-- Fix the approximant in the difference test while taking the weak
limit in the first factor. -/
theorem tangential_dual (a : ℕ) :
    Tendsto (fun b => ∫ z in Metric.ball p R,
        v b z * Divergence.realOp A (tangentialTest h η (v a)) z)
      atTop (𝓝 (∫ z in Metric.ball p R, g z * tangentialTest h η (v a) z)) := by
  obtain ⟨hf,hsub,hc⟩ := H.tangential_admissible ht hh hη hs a
  exact H.dual _ hf hsub hc

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
