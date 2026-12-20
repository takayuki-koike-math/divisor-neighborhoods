module

public import Bridges.TraceGTWeakV7

/-!
# Restriction of the half-ball problem of Lemma 2.3

The dual equation can be checked on the limit function. It is local since
the divergence operator preserves the support condition on tests.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Divergence
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

local notation "Box" => ANNS.BoxFormStokes.Model
open _root_.Metric
variable {r : ℕ} {i : Fin (r+1)} {p : Box r} {R : ℝ}
    {A : Fin (r+1) → Fin (r+1) → Box r → ℝ} {g : Box r → ℝ}
    {v : ℕ → Box r → ℝ} {u : Box r → ℝ}

local notation "B" => Metric.ball p R
local notation "μB" => volume.restrict (Metric.ball p R)

/-- Build the half-ball problem using the equation on the scalar limit. -/
theorem of_limit (radius : 0 < R)
    (coeff : ∀ j k, ContDiffOn ℝ ∞ (A j k) B)
    (positive : ∀ z ∈ closedBall p R, (Matrix.of fun j k => A j k z).PosDef)
    (elliptic : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedBall p R, ∀ w : Box r →L[ℝ] ℝ,
      ‖w‖ ^ 2 ≤ C * Poincare.quadratic A z w)
    (load : MemLp g 2 μB)
    (smooth : ∀ a, ∀ z ∈ closedBall p R, ContDiffAt ℝ ∞ (v a) z)
    (zero : ∀ a, ∀ z ∈ B, z i ≤ 0 → v a =ᶠ[𝓝 z] 0)
    (scalar : Tendsto (fun q : ℕ × ℕ => ∫ z in B, (v q.1 z - v q.2 z)^2) atTop (𝓝 0))
    (energy : Tendsto (fun q : ℕ × ℕ => ∫ z in B,
      ‖fderiv ℝ (v q.1 - v q.2) z‖^2) atTop (𝓝 0))
    (limit : ∀ᵐ z ∂μB, Tendsto (fun a => v a z) atTop (𝓝 (u z)))
    (dual : ∀ φ : Box r → ℝ, ContDiff ℝ ∞ φ →
      tsupport φ ⊆ B ∩ {z | 0 < z i} → HasCompactSupport φ →
      (∫ z in B, u z * realOp A φ z) = ∫ z in B, g z * φ z) :
    HalfBallProblem i p R A g v u := by
  refine ⟨radius,coeff,positive,elliptic,load,smooth,zero,scalar,energy,limit,?_⟩
  intro φ hφ hs hc
  have hm (a) : MemLp (v a) 2 μB :=
    memLp_ball fun z hz => (smooth a z hz).continuousAt.continuousWithinAt
  obtain ⟨b,hb⟩ := limit_sq hm scalar
  obtain ⟨s,hs',hae⟩ := ae_subsequence hm hb
  have he : b =ᵐ[μB] u := by
    filter_upwards [hae,limit] with z hz h
    exact tendsto_nhds_unique hz (h.comp hs'.tendsto_atTop)
  rw [← dual φ hφ hs hc]
  exact pairing_limit hm hb he (op_memLp coeff hφ (hs.trans inter_subset_left))

private theorem restrict_pair {x : Box r} {S : ℝ} (hle : ball x S ⊆ B) (w : Box r → ℝ)
    {φ : Box r → ℝ} (hs : tsupport φ ⊆ ball x S) :
    (∫ z in ball x S, w z * φ z) = ∫ z in B, w z * φ z := by
  have h (z) (hz : z ∉ ball x S) : w z * φ z = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hs h)),mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => h z (fun h' => hz (hle h')))]

/-- Restrict all graph and equation data to a ball with the same positive side. -/
theorem restrict_ball (H : HalfBallProblem i p R A g v u) {x : Box r} {S : ℝ}
    (hS : 0 < S) (hs : ball x S ⊆ B) :
    HalfBallProblem i x S A g v u := by
  have hk : closedBall x S ⊆ closedBall p R := by
    rw [← closure_ball x hS.ne']
    exact closure_minimal (hs.trans ball_subset_closedBall) isClosed_closedBall
  refine of_limit hS (fun j k => (H.coeff j k).mono hs)
    (fun z hz => H.positive z (hk hz)) ?_ (H.load.mono_measure (Measure.restrict_mono_set volume hs))
    (fun a z hz => H.smooth a z (hk hz)) (fun a z hz => H.zero a z (hs hz))
    ?_ ?_ (ae_restrict_of_ae_restrict_of_subset hs H.limit) ?_
  · obtain ⟨C,hC,h⟩ := H.elliptic
    exact ⟨C,hC,fun z hz => h z (hk hz)⟩
  · refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ H.scalar
    intro q
    have hi : IntegrableOn (fun z => (v q.1 z - v q.2 z)^2) B volume :=
      ((H.memLp q.1).sub (H.memLp q.2)).integrable_sq
    exact setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ => @hs _)
  · refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ H.energy
    intro q
    have hc : ContinuousOn (fun z => ‖fderiv ℝ (v q.1 - v q.2) z‖^2) (closedBall p R) :=
      fun z hz => ((((H.smooth q.1 z hz).sub (H.smooth q.2 z hz)).continuousAt_fderiv
        (by simp)).norm.pow 2).continuousWithinAt
    have hi : IntegrableOn (fun z => ‖fderiv ℝ (v q.1 - v q.2) z‖^2) B volume :=
      (hc.integrableOn_compact (isCompact_closedBall p R)).mono_set ball_subset_closedBall
    exact setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ => @hs _)
  · intro φ hφ hsub hc
    have h := hsub.trans inter_subset_left
    rw [restrict_pair hs u ((op_support A φ).trans h),restrict_pair hs g h]
    exact H.dual_limit φ hφ (hsub.trans (inter_subset_inter_left _ hs)) hc

/-- Restrict to a concentric smaller half-ball. -/
theorem shrink (H : HalfBallProblem i p R A g v u) {S : ℝ} (hS : 0 < S) (hle : S ≤ R) :
    HalfBallProblem i p S A g v u :=
  H.restrict_ball hS (ball_subset_ball hle)

/-- Use the same equation in smaller balls, also at interior points. -/
theorem recenter (H : HalfBallProblem i p R A g v u) {x : Box r}
    (hx : x ∈ B) :
    ∃ S : ℝ, ball x S ⊆ B ∧ HalfBallProblem i x S A g v u := by
  obtain ⟨S,hS,hs⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hx)
  exact ⟨S,hs,H.restrict_ball hS hs⟩

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
