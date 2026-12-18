module
public import Bridges.DiscMean

/-!
# Smooth functions and the ANNS subharmonicity criterion

The perturbation by ε times the squared norm is subharmonic on all
of U for ε positive. Use the ANNS comparison theorem on the fixed
disc before letting ε decrease to zero.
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

variable (ho : IsOpen U) (hf : ∀ x ∈ U, ContDiffAt ℝ 2 f x)

def perturb (ε : ℝ) (f : ℂ → ℝ) := f + ε • (fun z => ‖z‖ ^ 2)

theorem average_perturb (hi : CircleIntegrable f x r) (ε : ℝ) :
    circleAverage (perturb ε f) x r =
      circleAverage f x r + ε * (‖x‖^2 + r^2) := by
  have hn : CircleIntegrable (fun z => ‖z‖ ^ 2) x r :=
    (continuous_norm.pow 2).continuousOn.circleIntegrable'
  rw [perturb,circleAverage_add hi hn.const_smul,circleAverage_smul,circle_norm,smul_eq_mul]

include ho hf in
theorem perturb_subharmonic (hl : ∀ x ∈ U, 0 ≤ lap f x) {ε : ℝ} (he : 0 < ε) :
    SubharmonicOn (finite (perturb ε f)) U := by
  have hc : ContinuousOn f U :=
    fun y hy => (hf y hy).continuousAt.continuousWithinAt
  have hd : ContinuousOn (perturb ε f) U :=
    hc.add (continuousOn_const.smul (continuous_norm.pow 2).continuousOn)
  apply (finite_iff ho hd).mpr
  intro x hx
  have hs : -ε < lap f x / 4 := by linarith [hl x hx]
  have ht := (defect_limit (hf x hx)).eventually (lt_mem_nhds hs)
  filter_upwards [small_discs (ho.mem_nhds hx),ht] with r hr hr'
  have hfin : CircleIntegrable f x r := by
    apply ContinuousOn.circleIntegrable'
    rw [abs_of_pos hr.1]
    exact hc.mono (sphere_subset_closedBall.trans hr.2)
  rw [average_perturb hfin]
  have hm := (lt_div_iff₀ (sq_pos_of_pos hr.1)).mp hr'
  change f x + ε * ‖x‖ ^ 2 ≤ _
  linarith

include ho hf in
theorem subharmonic_iff :
    SubharmonicOn (finite f) U ↔ ∀ x ∈ U, 0 ≤ lap f x := by
  have hc : ContinuousOn f U :=
    fun y hy => (hf y hy).continuousAt.continuousWithinAt
  rw [finite_iff ho hc]
  constructor
  · intro hm x hx
    have hl : 0 ≤ lap f x / 4 :=
      ge_of_tendsto (defect_limit (hf x hx)) <| (hm x hx).mono fun r hr =>
        div_nonneg (sub_nonneg.mpr hr) (sq_nonneg r)
    linarith
  intro hl x hx
  filter_upwards [small_discs (ho.mem_nhds hx)] with r hr
  have hfin : CircleIntegrable f x r := by
    apply ContinuousOn.circleIntegrable'
    rw [abs_of_pos hr.1]
    exact hc.mono (sphere_subset_closedBall.trans hr.2)
  have he (ε : ℝ) (hε : 0 < ε) : f x ≤ circleAverage f x r + ε * r^2 := by
    have hd : ContinuousOn (perturb ε f) U :=
      hc.add (continuousOn_const.smul (continuous_norm.pow 2).continuousOn)
    have hb := mean hd (perturb_subharmonic ho hf hl hε) hr
    rw [average_perturb hfin] at hb
    change f x + ε * ‖x‖ ^ 2 ≤ _ at hb
    linarith
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := ge_of_tendsto ((ht.mul_const (r^2)).const_add (circleAverage f x r))
    (eventually_mem_nhdsWithin.mono he)
  simpa using h

theorem lap_eq (f : ℂ → ℝ) : lap f = Laplacian.laplacian f := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  funext z
  rw [iteratedFDeriv_two_apply,iteratedFDeriv_two_apply]
  rfl

include ho hf in
theorem laplacian_test :
    SubharmonicOn (finite f) U ↔ ∀ x ∈ U, 0 ≤ Laplacian.laplacian f x := by
  rw [subharmonic_iff ho hf,lap_eq]

end DivisorNeighborhoods.Disc
