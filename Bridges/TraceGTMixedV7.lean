module

public import Bridges.TraceGTShiftV7
public import Bridges.TraceGTTransferV7

/-!
# Mixed second derivatives tested across the face in Lemma 2.3

At fixed tangential displacement, transfer the difference to a compact
test and use the strong scalar convergence. Then let the displacement
tend to zero on the test side. This gives the L² dual bound whenever
at least one of the two differentiations is tangential.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Divergence _root_.Metric
open scoped Topology ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {r : ℕ} {i : Fin (r+1)} {p : Box r} {R : ℝ}
    {A : Fin (r+1) → Fin (r+1) → Box r → ℝ} {g : Box r → ℝ}
    {v : ℕ → Box r → ℝ} {u : Box r → ℝ} {h : Box r} {η : Box r → ℝ}

local notation "B" => Metric.ball p R
local notation "M" => Metric.ball p (R/2)
local notation "Q" => Metric.ball p (R/4)
local notation "e" => Pi.basisFun ℝ (Fin (r+1))

private theorem square_pair {μ : Measure (Box r)} {f φ : Box r → ℝ}
    (hf : MemLp f 2 μ) (hφ : MemLp φ 2 μ) :
    |∫ z, f z * φ z ∂μ| ≤ Real.sqrt (∫ z, f z ^ 2 ∂μ) * Real.sqrt (∫ z, φ z ^ 2 ∂μ) := by
  have he : (∫ z, f z * φ z ∂μ) = ⟪hf.toLp _,hφ.toLp _⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hφ.coeFn_toLp] with z hz hz'
    rw [Real.inner_apply,hz,hz',mul_comm]
  have hnorm {a : Box r → ℝ} (ha : MemLp a 2 μ) :
      Real.sqrt (∫ z, a z ^ 2 ∂μ) = ‖ha.toLp _‖ := by
    have hs : (∫ z, a z ^ 2 ∂μ) = ‖ha.toLp _‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ha.coeFn_toLp] with z hz
      rw [hz,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
    rw [hs,Real.sqrt_sq (norm_nonneg _)]
  rw [he,hnorm hf,hnorm hφ]
  exact abs_real_inner_le_norm _ _

private theorem on_ball_L2 {f : Box r → ℝ} (hf : ContinuousOn f (closedBall p R)) :
    MemLp f 2 (volume.restrict B) :=
  (memLp_two_iff_integrable_sq ((hf.mono ball_subset_closedBall).aestronglyMeasurable
    measurableSet_ball)).mpr (((hf.pow 2).integrableOn_compact
      (isCompact_closedBall p R)).mono_set ball_subset_closedBall)

private theorem restrict_pair {w : Box r → ℝ} (hR : 0 < R) (f : Box r → ℝ)
    (hs : tsupport w ⊆ M) : (∫ z in B, f z * w z) = ∫ z in M, f z * w z := by
  have he (z) (hz : z ∉ M) : f z * w z = 0 :=
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (mt (@hs z) hz))
  have hs' : M ⊆ B := ball_subset_ball (by linarith : R/2 ≤ R)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero he]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => he z (mt (@hs' z) hz)

private theorem derivative_pair_bound {f φ : Box r → ℝ} {C : ℝ}
    (hf : ∀ z ∈ closedBall p (R/2), ContDiffAt ℝ ∞ f z)
    (hη : ContDiff ℝ ∞ η) (he : ∀ z ∈ Q, η z = 1)
    (hb : (∫ z in M, η z ^ 2 * ‖fderiv ℝ f z‖ ^ 2) ≤ C)
    (k : Fin (r+1)) (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Q) :
    |∫ z in M, partialR k f z * φ z| ≤ Real.sqrt C * Real.sqrt (∫ z in M, (φ z)^2) := by
  have hd : ContinuousOn (fderiv ℝ f) (closedBall p (R/2)) :=
    fun z hz => ((hf z hz).continuousAt_fderiv (by simp)).continuousWithinAt
  let w := fun z => η z * partialR k f z
  have hw : MemLp w 2 (volume.restrict M) := on_ball_L2
    (hη.continuous.continuousOn.mul (hd.clm_apply continuousOn_const))
  have hmul : (∫ z in M, partialR k f z * φ z) = ∫ z in M, w z * φ z := by
    apply setIntegral_congr_fun measurableSet_ball
    intro z _
    by_cases hz : z ∈ tsupport φ
    · simp only [w,he z (hs hz),one_mul]
    simp only [image_eq_zero_of_notMem_tsupport hz,mul_zero]
  have hsq : (∫ z in M, w z ^ 2) ≤ C := by
    have hi := (hη.continuous.continuousOn.pow 2).mul (hd.norm.pow 2)
    refine le_trans (setIntegral_mono_on hw.integrable_sq
      ((hi.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
      measurableSet_ball ?_) hb
    intro z _
    have h : |partialR k f z| ≤ ‖fderiv ℝ f z‖ := by
      simpa only [partialR,Pi.basisFun_apply,Pi.norm_single,norm_one,mul_one,Real.norm_eq_abs]
        using (fderiv ℝ f z).le_opNorm (e k)
    change w z ^ 2 ≤ η z ^ 2 * ‖fderiv ℝ f z‖ ^ 2
    unfold w
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2) (sq_nonneg _)
  rw [hmul]
  exact (square_pair hw (on_ball_L2 hφ.continuous.continuousOn)).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _))

variable (H : HalfBallProblem i p R A g v u)
include H

private theorem forward_smooth_at (a : ℕ) (hh : ‖h‖ < R/4) (z) (hz : z ∈ closedBall p (R/2)) :
    ContDiffAt ℝ ∞ (forward h (v a)) z := by
  have hz' : z+h ∈ closedBall p R := by
    rw [mem_closedBall] at hz ⊢
    apply le_trans (dist_triangle (z+h) z p)
    rw [dist_comm (z+h) z,dist_self_add_right]
    linarith [H.radius]
  have hv := H.smooth a z (closedBall_subset_closedBall (by linarith [H.radius] : R/2 ≤ R) hz)
  have hs : ContDiffAt ℝ ∞ (fun y => v a (y+h)) z :=
    (H.smooth a _ hz').comp z (contDiffAt_id.add contDiffAt_const)
  exact (hs.sub hv).div_const _

/-- For a fixed displacement it suffices to bound the weighted energies
eventually in the index. The starting index can depend on the step. -/
theorem mixed_step {C : ℝ} (hη : ContDiff ℝ ∞ η) (he : ∀ z ∈ Q, η z = 1)
    (hh : ‖h‖ < R/4)
    (hb : ∀ᶠ a in atTop, (∫ z in M, η z ^ 2 * ‖fderiv ℝ (forward h (v a)) z‖ ^ 2) ≤ C)
    (k : Fin (r+1)) {φ : Box r → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Q) :
    |∫ z in B, u z * (-backward h (partialR k φ) z)| ≤
      Real.sqrt C * Real.sqrt (∫ z in B, (φ z)^2) := by
  have hM : tsupport φ ⊆ M := hs.trans (ball_subset_ball (by linarith [H.radius]))
  have hM' : tsupport (partialR k φ) ⊆ M :=
    (tsupport_fderiv_apply_subset ℝ (e k)).trans hM
  have hd : Continuous (partialR k φ) :=
    ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hc : Continuous (fun z => -backward h (partialR k φ) z) :=
    ((hd.sub (hd.comp (continuous_id.sub continuous_const))).div_const _).neg
  obtain ⟨_,hval,hlim⟩ := H.scalar_limit
  have hm : MemLp (fun z => -backward h (partialR k φ) z) 2 (volume.restrict B) :=
    on_ball_L2 hc.continuousOn
  apply le_of_tendsto (pairing_limit H.memLp hlim hval hm).abs
  filter_upwards [hb] with a ha
  have hv : ContinuousOn (v a) B :=
    fun z hz => (H.smooth a z (ball_subset_closedBall hz)).continuousAt.continuousWithinAt
  have hf : ContDiffOn ℝ ∞ (forward h (v a)) M :=
    fun z hz => (H.forward_smooth_at a hh z (ball_subset_closedBall hz)).contDiffWithinAt
  rw [difference_pair hv hd hh hM',restrict_pair H.radius _ hM',
    integrate_partial k hf hφ.contDiffOn hM,abs_neg]
  simp_rw [sq,restrict_pair H.radius φ hM]
  simp_rw [← sq]
  exact derivative_pair_bound (H.forward_smooth_at a hh) hη he ha k hφ hs

omit H in
private theorem backward_limit (j : Fin (r+1)) {ψ : Box r → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (z : Box r) :
    Tendsto (fun t : ℝ => -backward ((-t) • e j) ψ z)
      (𝓝[>] 0) (𝓝 (partialR j ψ z)) := by
  have hl : HasDerivAt (fun t : ℝ => z + t • e j) (e j) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (e j)).const_add z
  have hd := ((hψ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hl)
  simp only [zero_smul,add_zero] at hd
  refine hd.tendsto_slope_zero_right.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [Function.comp_apply,zero_add,zero_smul,add_zero,smul_eq_mul,backward,
    norm_smul,norm_neg,Real.norm_of_nonneg ht'.le,Pi.basisFun_apply,Pi.norm_single,norm_one,
    mul_one,neg_smul,sub_neg_eq_add]
  ring

private theorem backward_pair_limit (j : Fin (r+1)) {ψ : Box r → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun t : ℝ => ∫ z in B, u z * (-backward ((-t) • e j) ψ z))
      (𝓝[>] 0) (𝓝 (∫ z in B, u z * partialR j ψ z)) := by
  obtain ⟨b,he,_⟩ := H.scalar_limit
  have hu : MemLp u 2 (volume.restrict B) := (Lp.memLp b).ae_eq he
  have : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨D,hD⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hψ.fderiv_right (m := ∞) (by simp)).continuous
  have hm (h : Box r) : Continuous (fun z => -backward h ψ z) :=
    ((hψ.continuous.sub (hψ.continuous.comp (continuous_id.sub continuous_const))).div_const _).neg
  have hbound (z h : Box r) (hh : 0 < ‖h‖) : ‖-backward h ψ z‖ ≤ D := by
    have hd := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hψ.differentiable (by simp) x) (fun x _ => hD x)
      (mem_univ (z-h)) (mem_univ z)
    rw [backward,norm_neg,norm_div,Real.norm_of_nonneg hh.le,div_le_iff₀ hh]
    simpa only [sub_sub_cancel] using hd
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖u z‖ * D)
    (Eventually.of_forall fun t => hu.aestronglyMeasurable.mul (hm _).aestronglyMeasurable)
    ?_ ((hu.integrable (by norm_num)).norm.mul_const D)
    (Eventually.of_forall fun z => tendsto_const_nhds.mul (backward_limit j hψ z))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hh : 0 < ‖(-t) • e j‖ := by
    simpa only [norm_smul,norm_neg,Real.norm_of_nonneg ht'.le,Pi.basisFun_apply,Pi.norm_single,
      norm_one,mul_one] using ht'
  filter_upwards with z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hbound _ _ hh) (norm_nonneg _)

/-- Uniform tangential difference estimates yield a bound on all mixed
second derivative pairings of the zero extension across the flat face. -/
theorem mixed_bound (hη : ContDiff ℝ ∞ η) (he : ∀ z ∈ Q, η z = 1)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Box r, h i = 0 → 0 < ‖h‖ → ‖h‖ < R/4 →
      ∀ᶠ a in atTop, (∫ z in M, η z ^ 2 * ‖fderiv ℝ (forward h (v a)) z‖ ^ 2) ≤ C) :
    ∃ C : ℝ, ∀ j ≠ i, ∀ k, ∀ φ : Box r → ℝ, ContDiff ℝ ∞ φ →
      tsupport φ ⊆ Q → HasCompactSupport φ →
      |∫ z in B, u z * partialR j (partialR k φ) z| ≤ C * Real.sqrt (∫ z in B, (φ z)^2) := by
  obtain ⟨C,_,hC⟩ := hb
  refine ⟨Real.sqrt C,fun j hj k φ hφ hs hc => ?_⟩
  have hd : ContDiff ℝ ∞ (partialR k φ) :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hc' : HasCompactSupport (partialR k φ) :=
    hc.mono' ((subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ (e k)))
  apply le_of_tendsto (H.backward_pair_limit j hd hc').abs
  have hR : 0 < R/4 := by linarith [H.radius]
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with t ht htR
  have ht' : 0 < t := ht
  have hnorm : ‖(-t) • e j‖ = t := by
    rw [norm_smul,norm_neg,Real.norm_of_nonneg ht'.le,Pi.basisFun_apply,Pi.norm_single,
      norm_one,mul_one]
  have hstep : ‖(-t) • e j‖ < R/4 := hnorm.trans_lt htR
  have htan : ((-t) • e j) i = 0 := by
    rw [Pi.smul_apply,Pi.basisFun_apply,Pi.single_eq_of_ne (Ne.symm hj),smul_zero]
  exact H.mixed_step hη he hstep (hC _ htan (ht'.trans_eq hnorm.symm) hstep) k hφ hs


end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
