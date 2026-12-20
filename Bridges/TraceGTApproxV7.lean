module

public import Bridges.TraceGTShiftV7

/-!
# Approximating a tangential derivative across the flat face

Choose a smooth reference approximant first, then a displacement for
that approximant, and only then a sufficiently late term of the original
sequence. The unweighted difference estimate controls the change of
index independently of the displacement.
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
    {v : ℕ → Box r → ℝ} {u : Box r → ℝ} {h : Box r}

local notation "B" => Metric.ball p R
local notation "M" => Metric.ball p (R/2)
local notation "Q" => Metric.ball p (R/4)
local notation "e" => Pi.basisFun ℝ (Fin (r+1))

local notation "μB" => volume.restrict (Metric.ball p R)
local notation "μM" => volume.restrict (Metric.ball p (R/2))

private theorem step_inside (hh : ‖h‖ < R/4) {z : Box r}
    (hz : z ∈ closedBall p (R/2)) : z + h ∈ B := by
  rw [mem_closedBall] at hz
  rw [mem_ball]
  apply lt_of_le_of_lt (dist_triangle (z+h) z p)
  rw [dist_comm (z+h) z,dist_self_add_right]
  linarith [norm_nonneg h]

variable (H : HalfBallProblem i p R A g v u)
include H

private theorem flow_smooth (a : ℕ) (hh : ‖h‖ < R/4) (z) (hz : z ∈ closedBall p (R/2)) :
    ContDiffAt ℝ ∞ (forward h (v a)) z := by
  have hv := H.smooth a z (closedBall_subset_closedBall (by linarith [H.radius] : R/2 ≤ R) hz)
  have hs : ContDiffAt ℝ ∞ (fun y => v a (y+h)) z :=
    (H.smooth a _ (ball_subset_closedBall (step_inside hh hz))).comp z
      (contDiffAt_id.add contDiffAt_const)
  exact (hs.sub hv).div_const _

private theorem flow_zero (a : ℕ) (hh : ‖h‖ < R/4) (hi : h i = 0)
    (z) (hz : z ∈ Q) (hz' : z i ≤ 0) : forward h (v a) =ᶠ[𝓝 z] 0 := by
  have hzM : z ∈ M := ball_subset_ball (by linarith [H.radius]) hz
  have hzB : z ∈ B := ball_subset_ball (by linarith [H.radius]) hz
  have hzP := step_inside hh (ball_subset_closedBall hzM)
  have ha : (z+h) i ≤ 0 := by simpa only [Pi.add_apply,hi,add_zero] using hz'
  have he := (H.zero a _ hzP ha).comp_tendsto
    (show Tendsto (fun x => x+h) (𝓝 z) (𝓝 (z+h)) from
      (continuous_id.add continuous_const).continuousAt)
  filter_upwards [H.zero a z hzB hz',he] with y hy hy'
  change v a (y+h) = 0 at hy'
  change v a y = 0 at hy
  simp only [forward,hy',hy,sub_self,zero_div,Pi.zero_apply]

private theorem flow_memLp (a : ℕ) (hh : ‖h‖ < R/4) : MemLp (forward h (v a)) 2 μM := by
  have hc : ContinuousOn (forward h (v a)) (closedBall p (R/2)) :=
    fun z hz => (H.flow_smooth a hh z hz).continuousAt.continuousWithinAt
  exact (memLp_two_iff_integrable_sq ((hc.mono ball_subset_closedBall).aestronglyMeasurable
    measurableSet_ball)).mpr (((hc.pow 2).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)

omit H in
private theorem norm_step (j : Fin (r+1)) {t : ℝ} (ht : 0 < t) : ‖t • e j‖ = t := by
  rw [norm_smul,Real.norm_of_nonneg ht.le,Pi.basisFun_apply,Pi.norm_single,norm_one,mul_one]

private theorem flow_limit_at (j : Fin (r+1)) (a : ℕ) (z) (hz : z ∈ M) :
    Tendsto (fun t : ℝ => forward (t • e j) (v a) z)
      (𝓝[>] 0) (𝓝 (partialR j (v a) z)) := by
  have hl : HasDerivAt (fun t : ℝ => z + t • e j) (e j) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (e j)).const_add z
  have hzB : z ∈ B := ball_subset_ball (by linarith [H.radius]) hz
  have ha := (H.smooth a z (ball_subset_closedBall hzB)).differentiableAt (by simp)
  have ha' : DifferentiableAt ℝ (v a) (z + (0:ℝ) • e j) := by simpa using ha
  have hd := ha'.hasFDerivAt.comp_hasDerivAt 0 hl
  simp only [zero_smul,add_zero] at hd
  refine hd.tendsto_slope_zero_right.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [Function.comp_apply,zero_add,zero_smul,add_zero,smul_eq_mul,forward,norm_step j ht']
  ring

private theorem flow_limit (j : Fin (r+1)) (a : ℕ) :
    Tendsto (fun t : ℝ => ∫ z in M, (forward (t • e j) (v a) z - partialR j (v a) z)^2)
      (𝓝[>] 0) (𝓝 0) := by
  have hd : ContinuousOn (fderiv ℝ (v a)) (closedBall p R) :=
    fun z hz => ((H.smooth a z hz).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨D,hD⟩ := (isCompact_closedBall p R).exists_bound_of_continuousOn hd
  have hM : M ⊆ B := ball_subset_ball (by linarith [H.radius])
  have hR : 0 < R/4 := by linarith [H.radius]
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < ‖t • e j‖ ∧ ‖t • e j‖ < R/4 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with t ht htR
    rw [norm_step j ht]
    exact ⟨ht,htR⟩
  have : IsFiniteMeasure μM := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi : Integrable (fun _ : Box r => (D+D)^2) μM := integrable_const _
  conv_rhs => rw [← integral_zero (μ := μM) (G := ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · filter_upwards [hev] with t ht
    have hp := (H.partial_memLp j a).mono_measure (Measure.restrict_mono hM le_rfl)
    exact ((H.flow_memLp a ht.2).sub hp).integrable_sq.aestronglyMeasurable
  · filter_upwards [hev] with t ht
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hzB := ball_subset_closedBall (hM hz)
    have hf : ‖forward (t • e j) (v a) z‖ ≤ D := by
      rw [forward,norm_div,Real.norm_of_nonneg ht.1.le,div_le_iff₀ ht.1]
      have hs := (convex_closedBall p R).norm_image_sub_le_of_norm_fderiv_le
        (fun x hx => (H.smooth a x hx).differentiableAt (by simp)) hD hzB
        (ball_subset_closedBall (step_inside ht.2 (ball_subset_closedBall hz)))
      simpa only [add_sub_cancel_left] using hs
    have hp : ‖partialR j (v a) z‖ ≤ D := by
      apply le_trans _ (hD z hzB)
      simpa only [partialR,Pi.basisFun_apply,Pi.norm_single,norm_one,mul_one]
        using (fderiv ℝ (v a) z).le_opNorm (e j)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hf hp)) 2
  · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    simpa only [sub_self,zero_pow (by decide : 2 ≠ 0)] using
      ((H.flow_limit_at j a z hz).sub_const (partialR j (v a) z)).pow 2

omit H in
private theorem three_errors {μ : Measure (Box r)} {w x y z : Box r → ℝ}
    (hw : MemLp w 2 μ) (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) (hz : MemLp z 2 μ) :
    (∫ a, (w a-z a)^2 ∂μ) ≤ 3 * ((∫ a, (w a-x a)^2 ∂μ) +
      (∫ a, (x a-y a)^2 ∂μ) + (∫ a, (y a-z a)^2 ∂μ)) := by
  have h₁ := (hw.sub hx).integrable_sq
  have h₂ := (hx.sub hy).integrable_sq
  have h₃ := (hy.sub hz).integrable_sq
  simp only [Pi.sub_apply] at h₁ h₂ h₃
  have h₁₂ : Integrable (fun a => (w a-x a)^2 + (x a-y a)^2) μ := h₁.add h₂
  rw [← integral_add h₁ h₂,← integral_add h₁₂ h₃,← integral_const_mul]
  refine integral_mono (hw.sub hz).integrable_sq (((h₁.add h₂).add h₃).const_mul 3) ?_
  intro a
  change (w a-z a)^2 ≤ 3 * (((w a-x a)^2 + (x a-y a)^2) + (y a-z a)^2)
  nlinarith [sq_nonneg ((w a-x a)-(x a-y a)),sq_nonneg ((x a-y a)-(y a-z a)),
    sq_nonneg ((w a-x a)-(y a-z a))]

private theorem change_index (a c : ℕ) (hh : ‖h‖ < R/4) :
    (∫ z in M, (forward h (v a) z - forward h (v c) z)^2) ≤
      ∫ z in B, ‖fderiv ℝ (v a - v c) z‖^2 := by
  have he (z : Box r) :
      forward h (v a) z - forward h (v c) z = forward h (v a - v c) z := by
    simp only [forward,Pi.sub_apply]
    ring
  simp_rw [he]
  exact forward_integral_le (fun z hz => (H.smooth a z hz).sub (H.smooth c z hz)) hh

private theorem derivative_error {j : Fin (r+1)} {b : Lp ℝ 2 μB}
    (hb : Tendsto (fun a => (H.partial_memLp j a).toLp _) atTop (𝓝 b)) :
    Tendsto (fun a => ∫ z in B, (partialR j (v a) z - b z)^2) atTop (𝓝 0) := by
  have ht := ((hb.sub_const b).norm).pow 2
  simp only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at ht
  refine ht.congr' (Eventually.of_forall fun a => ?_)
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub ((H.partial_memLp j a).toLp _) b,
    (H.partial_memLp j a).coeFn_toLp] with z hz he
  rw [hz,Pi.sub_apply,he,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

private theorem choose_step {j : Fin (r+1)} (hj : j ≠ i) {b : Lp ℝ 2 μB}
    (hb : Tendsto (fun a => (H.partial_memLp j a).toLp _) atTop (𝓝 b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Box r, h i = 0 ∧ 0 < ‖h‖ ∧ ‖h‖ < R/4 ∧
      ∀ᶠ a in atTop, (∫ z in Q, (forward h (v a) z - b z)^2) ≤ ε := by
  have hs : 0 < ε/9 := by positivity
  obtain ⟨q,hq⟩ := eventually_atTop.mp (H.energy.eventually (gt_mem_nhds hs))
  obtain ⟨c,hc,hc'⟩ := ((eventually_ge_atTop q.2).and
    ((H.derivative_error hb).eventually (gt_mem_nhds hs))).exists
  have hR : 0 < R/4 := by linarith [H.radius]
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < R/4 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with t ht htR
    exact ⟨ht,htR⟩
  obtain ⟨t,⟨ht,ht'⟩,he⟩ := (hev.and ((H.flow_limit j c).eventually (gt_mem_nhds hs))).exists
  let h := t • e j
  have hnorm : ‖h‖ = t := norm_step j ht
  have hh : ‖h‖ < R/4 := hnorm.trans_lt ht'
  have hi : h i = 0 := by
    simp only [h,Pi.smul_apply,Pi.basisFun_apply,Pi.single_eq_of_ne (Ne.symm hj),smul_zero]
  refine ⟨h,hi,ht.trans_eq hnorm.symm,hh,?_⟩
  filter_upwards [eventually_ge_atTop q.1] with a ha
  have hM : M ⊆ B := ball_subset_ball (by linarith [H.radius])
  have hQ : Q ⊆ M := ball_subset_ball (by linarith [H.radius])
  have hm : μM ≤ μB := Measure.restrict_mono hM le_rfl
  have hbM := (Lp.memLp b).mono_measure hm
  have hv := H.flow_memLp a hh
  have h₁ : (∫ z in M, (forward h (v a) z - forward h (v c) z)^2) < ε/9 :=
    (H.change_index a c hh).trans_lt (hq (a,c) ⟨ha,hc⟩)
  have h₂ : (∫ z in M, (forward h (v c) z - partialR j (v c) z)^2) < ε/9 := he
  have h₃ : (∫ z in M, (partialR j (v c) z - b z)^2) < ε/9 :=
    lt_of_le_of_lt (setIntegral_mono_set ((H.partial_memLp j c).sub (Lp.memLp b)).integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ => @hM _)) hc'
  refine (setIntegral_mono_set (hv.sub hbM).integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ => @hQ _)).trans ?_
  apply le_trans (three_errors hv (H.flow_memLp c hh) ((H.partial_memLp j c).mono_measure hm) hbM)
  linarith

private theorem remove_cutoff {η : Box r → ℝ} (hη : ContDiff ℝ ∞ η)
    (he : ∀ z ∈ Q, η z = 1) (hh : ‖h‖ < R/4) (a : ℕ) :
    (∫ z in Q, ‖fderiv ℝ (forward h (v a)) z‖^2) ≤
      ∫ z in M, η z ^ 2 * ‖fderiv ℝ (forward h (v a)) z‖ ^ 2 := by
  have hd : ContinuousOn (fderiv ℝ (forward h (v a))) (closedBall p (R/2)) :=
    fun z hz => ((H.flow_smooth a hh z hz).continuousAt_fderiv (by simp)).continuousWithinAt
  have hc := (hη.continuous.continuousOn.pow 2).mul (hd.norm.pow 2)
  have hi := (hc.integrableOn_compact (μ := volume) (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall
  have hQ : Q ⊆ M := ball_subset_ball (by linarith [H.radius])
  refine le_trans (le_of_eq ?_) (setIntegral_mono_set (s := Q) hi
    (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (Eventually.of_forall fun _ => @hQ _))
  exact setIntegral_congr_fun measurableSet_ball fun z hz => by
    simp only [he _ hz,one_pow,one_mul]

/-- A diagonal choice of tangential quotients converges strongly in L²
to the weak derivative. It preserves vanishing near the nonpositive side
and gives a single gradient bound on the quarter ball. -/
theorem tangential_approx
    (hest : ∃ η : Box r → ℝ, ContDiff ℝ ∞ η ∧ (∀ z ∈ Q, η z = 1) ∧ tsupport η ⊆ M ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ h : Box r, h i = 0 → 0 < ‖h‖ → ‖h‖ < R/4 →
        ∀ᶠ a in atTop, (∫ z in M, η z ^ 2 * ‖fderiv ℝ (forward h (v a)) z‖ ^ 2) ≤ L)
    {j : Fin (r+1)} (hj : j ≠ i) {b : Lp ℝ 2 μB}
    (hb : Tendsto (fun a => (H.partial_memLp j a).toLp _) atTop (𝓝 b)) :
    ∃ f : ℕ → Box r → ℝ,
      (∀ a, ∀ z ∈ closedBall p (R/4), ContDiffAt ℝ ∞ (f a) z) ∧
      (∀ a, ∀ z ∈ Q, z i ≤ 0 → f a =ᶠ[𝓝 z] 0) ∧
      Tendsto (fun a => ∫ z in Q, (f a z - b z)^2) atTop (𝓝 0) ∧
      ∃ C : ℝ, ∀ a, (∫ z in Q, ‖fderiv ℝ (f a) z‖^2) ≤ C := by
  obtain ⟨η,hη,he,_,L,_,hL⟩ := hest
  have hsub : closedBall p (R/4) ⊆ closedBall p (R/2) :=
    closedBall_subset_closedBall (by linarith [H.radius])
  have hchoose (n : ℕ) : ∃ F : Box r → ℝ, (∀ z ∈ closedBall p (R/4), ContDiffAt ℝ ∞ F z) ∧
      (∀ z ∈ Q, z i ≤ 0 → F =ᶠ[𝓝 z] 0) ∧ (∫ z in Q, (F z - b z)^2) ≤ 1 / ((n:ℝ)+1) ∧
      (∫ z in Q, ‖fderiv ℝ F z‖^2) ≤ L := by
    obtain ⟨h,hi,hp,hh,ht⟩ := H.choose_step hj hb
      (show 0 < 1 / ((n:ℝ)+1) by positivity)
    obtain ⟨a,ha,ha'⟩ := (ht.and (hL h hi hp hh)).exists
    exact ⟨forward h (v a),fun z hz => H.flow_smooth a hh z (hsub hz),H.flow_zero a hh hi,
      ha,(H.remove_cutoff hη he hh a).trans ha'⟩
  choose f hf hz ht hbound using hchoose
  exact ⟨f,hf,hz,squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) ht
    tendsto_one_div_add_atTop_nhds_zero_nat,L,hbound⟩

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
