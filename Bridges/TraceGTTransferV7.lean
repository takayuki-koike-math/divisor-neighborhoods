module

public import Bridges.TraceGTTangentialV7

/-!
# Moving the tangential difference onto the flux in Lemma 2.3

First integrate the divergence against a smooth approximant. Translation
invariance then moves the backward difference off the test and produces
the forward difference on the flux and on the right hand side.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Divergence
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

local notation "Box" => ANNS.BoxFormStokes.Model

variable {r : ℕ} {i : Fin (r+1)} {p : Box r} {R : ℝ}
    {A : Fin (r+1) → Fin (r+1) → Box r → ℝ} {g : Box r → ℝ}
    {v : ℕ → Box r → ℝ} {u : Box r → ℝ} {h : Box r}

local notation "B" => Metric.ball p R

private theorem supported_product {f w : Box r → ℝ}
    (hf : ContinuousOn f B) (hw : ContinuousOn w B) (hs : tsupport w ⊆ B) :
    Integrable (fun z => f z * w z) volume := by
  have hk := (isCompact_closedBall p R).of_isClosed_subset (isClosed_tsupport w)
    (hs.trans Metric.ball_subset_closedBall)
  have hh : Function.support (fun z => f z * w z) ⊆ tsupport w :=
    (subset_tsupport _).trans tsupport_mul_subset_right
  exact (integrableOn_iff_integrable_of_support_subset hh).mp
    (((hf.mul hw).mono hs).integrableOn_compact hk)

private theorem partial_support (j : Fin (r+1)) (f : Box r → ℝ) :
    tsupport (partialR j f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ _

private theorem partial_smooth (j : Fin (r+1)) {f : Box r → ℝ} (hf : ContDiffOn ℝ ∞ f B) :
    ContDiffOn ℝ ∞ (partialR j f) B :=
  (hf.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const

theorem integrate_partial (j : Fin (r+1)) {f w : Box r → ℝ}
    (hf : ContDiffOn ℝ ∞ f B) (hw : ContDiffOn ℝ ∞ w B) (hs : tsupport w ⊆ B) :
    (∫ z in B, f z * partialR j w z) = -(∫ z in B, partialR j f z * w z) := by
  have hder := (partial_support j w).trans hs
  have hh (a b : Box r → ℝ) (hb : tsupport b ⊆ B) :
      (∫ z in B, a z * b z) = ∫ z, a z * b z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (mt (@hb z) hz),mul_zero]
  rw [hh _ _ hder,hh _ _ hs]
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (supported_product (partial_smooth j hf).continuousOn hw.continuousOn hs)
    (supported_product hf.continuousOn (partial_smooth j hw).continuousOn hder)
    (supported_product hf.continuousOn hw.continuousOn hs) ?_ ?_
  · exact fun z hz => (hf.differentiableOn (by simp)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hs hz))
  · intro z _
    by_cases hz : z ∈ tsupport w
    · exact (hw.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds (hs hz))
    exact (differentiableAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hz)

private theorem divergence_pair {f φ : Box r → ℝ}
    (hA : ∀ j k, ContDiffOn ℝ ∞ (A j k) B) (hf : ContDiffOn ℝ ∞ f B)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ B) :
    (∫ z in B, f z * realOp A φ z) =
      -(∫ z in B, ∑ k, (∑ j, A j k z * partialR j f z) * partialR k φ z) := by
  let q := fun j z => ∑ k, A j k z * partialR k φ z
  have hq (j) : ContDiffOn ℝ ∞ (q j) B :=
    ContDiffOn.sum fun k _ => (hA j k).mul (partial_smooth k hφ.contDiffOn)
  have hsub (j) : tsupport (q j) ⊆ B := by
    refine Subset.trans (closure_minimal ?_ (isClosed_tsupport φ)) hs
    intro z hz
    by_contra h
    exact hz (Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ <|
      image_eq_zero_of_notMem_tsupport (mt (@partial_support _ k φ z) h))
  have h₁ (j) : Integrable (fun z => f z * partialR j (q j) z) (volume.restrict B) :=
    (supported_product hf.continuousOn (partial_smooth j (hq j)).continuousOn
      ((partial_support j _).trans (hsub j))).restrict
  have h₂ (j) : Integrable (fun z => partialR j f z * q j z) (volume.restrict B) :=
    (supported_product (partial_smooth j hf).continuousOn (hq j).continuousOn (hsub j)).restrict
  calc
    _ = ∑ j, ∫ z in B, f z * partialR j (q j) z := by
      rw [← integral_finsetSum _ (fun j _ => h₁ j)]
      apply integral_congr_ae
      filter_upwards with z
      exact Finset.mul_sum _ _ _
    _ = ∑ j, -(∫ z in B, partialR j f z * q j z) :=
      Finset.sum_congr rfl fun j _ => integrate_partial j hf (hq j) (hsub j)
    _ = _ := by
      rw [Finset.sum_neg_distrib,← integral_finsetSum _ (fun j _ => h₂ j)]
      congr 1
      apply integral_congr_ae
      filter_upwards with z
      simp only [q,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem shifted {z : Box r} (hh : ‖h‖ < R/4) (hz : z ∈ Metric.ball p (R/2)) :
    z + h ∈ B := by
  rw [Metric.mem_ball] at hz ⊢
  refine lt_of_le_of_lt (dist_triangle (z+h) z p) ?_
  rw [dist_comm (z+h) z,dist_self_add_right]
  linarith [norm_nonneg h]

private theorem forward_continuous {f : Box r → ℝ} (hf : ContinuousOn f B)
    (hh : ‖h‖ < R/4) : ContinuousOn (forward h f) (Metric.ball p (R/2)) := by
  have hsub : Metric.ball p (R/2) ⊆ B :=
    Metric.ball_subset_ball (by linarith [norm_nonneg h])
  have hc : ContinuousOn (fun z => f (z+h)) (Metric.ball p (R/2)) :=
    hf.comp (continuous_id.add continuous_const).continuousOn (fun _ hz => shifted hh hz)
  exact (hc.sub (hf.mono hsub)).div_const _

/-- Transfer the negative backward difference onto the other factor.
Only the values of f on the ball are used. -/
theorem difference_pair {f w : Box r → ℝ}
    (hf : ContinuousOn f B) (hw : Continuous w) (hh : ‖h‖ < R/4)
    (hs : tsupport w ⊆ Metric.ball p (R/2)) :
    (∫ z in B, f z * (-backward h w z)) = ∫ z in B, forward h f z * w z := by
  have hsub : Metric.ball p (R/2) ⊆ B :=
    Metric.ball_subset_ball (by linarith [norm_nonneg h])
  have hs' : tsupport (fun z => w (z-h)) ⊆ B := by
    intro z hz
    have hz' : z-h ∈ tsupport w :=
      tsupport_comp_subset_preimage w (continuous_id.sub continuous_const) hz
    simpa only [sub_add_cancel] using shifted hh (hs hz')
  have h₀ := supported_product hf hw.continuousOn (hs.trans hsub)
  have h₁ : Integrable (fun z => f z * w (z-h)) volume :=
    supported_product hf (hw.comp (continuous_id.sub continuous_const)).continuousOn hs'
  have h₂ : Integrable (fun z => f (z+h) * w z) volume :=
    supported_product (hf.comp (continuous_id.add continuous_const).continuousOn
      (fun _ hz => shifted hh hz)) hw.continuousOn hs
  have eq : (∫ z in B, f z * w (z-h)) = ∫ z in B, f (z+h) * w z := by
    have e₁ : (∫ z in B, f z * w (z-h)) = ∫ z, f z * w (z-h) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have he := image_eq_zero_of_notMem_tsupport (mt (@hs' z) hz)
      exact mul_eq_zero_of_right _ he
    have e₂ : (∫ z in B, f (z+h) * w z) = ∫ z, f (z+h) * w z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport w from fun hz' => hz (hsub (hs hz'))),
        mul_zero]
    rw [e₁,e₂,← integral_add_right_eq_self (fun z => f z * w (z-h)) h]
    simp only [add_sub_cancel_right]
  have e₁ (z) : f z * (-backward h w z) = (f z * w (z-h) - f z * w z) / ‖h‖ := by
    rw [backward]
    ring
  have e₂ (z) : forward h f z * w z = (f (z+h) * w z - f z * w z) / ‖h‖ := by
    rw [forward]
    ring
  simp_rw [e₁,e₂]
  rw [integral_div,integral_div,integral_sub h₁.restrict h₀.restrict,
    integral_sub h₂.restrict h₀.restrict,eq]

private theorem partial_backward {w : Box r → ℝ} (hw : ContDiff ℝ ∞ w) (k : Fin (r+1)) (z : Box r) :
    partialR k (-(backward h w)) z = -backward h (partialR k w) z := by
  let t := fun y : Box r => y - h
  have ht : DifferentiableAt ℝ t z := differentiableAt_id.sub_const h
  have hd := hw.differentiable (by simp)
  have hdiv : backward h w = fun y => ‖h‖⁻¹ * (w - w ∘ t) y := by
    ext y
    simp only [backward,div_eq_inv_mul,Pi.sub_apply,Function.comp_apply,t]
  rw [partialR,fderiv_neg,hdiv,fderiv_const_mul ((hd z).sub ((hd (t z)).comp z ht)),
    fderiv_sub (hd z) ((hd (t z)).comp z ht),fderiv_comp z (hd (t z)) ht]
  have he : fderiv ℝ t z = ContinuousLinearMap.id ℝ (Box r) :=
    ((hasFDerivAt_id z).sub_const h).fderiv
  rw [he]
  simp [partialR,backward,t,div_eq_inv_mul]

variable (H : HalfBallProblem i p R A g v u)
    (ht : h i = 0) (hh : ‖h‖ < R/4)
    {η : Box r → ℝ} (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Metric.ball p (R/2))

include H ht hh hη hs in
/-- With the test approximant fixed, the tangential difference of the
flux pairs with the gradient of the localized difference. The minus
sign on the load comes from the convention for the Laplacian in v7. -/
theorem tangential_transfer (a : ℕ) :
    Tendsto (fun b => ∫ z in B, ∑ k,
      forward h (fun y => ∑ j, A j k y * partialR j (v b) y) z *
        partialR k (weightedDifference h η (v a)) z)
      atTop (𝓝 (-(∫ z in B, g z * tangentialTest h η (v a) z))) := by
  let w := weightedDifference h η (v a)
  let φ := tangentialTest h η (v a)
  have hw : ContDiff ℝ ∞ w := H.weighted_smooth hh hη hs a
  have hw' : tsupport w ⊆ Metric.ball p (R/2) :=
    (H.weighted_support ht hh hs a).trans inter_subset_left
  obtain ⟨hφ,hsub,_⟩ := H.tangential_admissible ht hh hη hs a
  have hφ' : tsupport φ ⊆ B := hsub.trans inter_subset_left
  have hd := (H.tangential_dual ht hh hη hs a).neg
  refine hd.congr' (Eventually.of_forall fun b => ?_)
  have hv : ContDiffOn ℝ ∞ (v b) B :=
    fun z hz => (H.smooth b z (Metric.ball_subset_closedBall hz)).contDiffWithinAt
  let F := fun k z => ∑ j, A j k z * partialR j (v b) z
  have hF (k) : ContinuousOn (F k) B := by
    apply continuousOn_finsetSum
    exact fun j _ => (H.coeff j k).continuousOn.mul (partial_smooth j hv).continuousOn
  have dW (k) : Continuous (partialR k w) :=
    ((hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have dS (k) : tsupport (partialR k w) ⊆ Metric.ball p (R/2) :=
    (partial_support k w).trans hw'
  have ha (k) : Integrable (fun z => F k z * partialR k φ z) (volume.restrict B) :=
    (supported_product (hF k) (partial_smooth k hφ.contDiffOn).continuousOn
      ((partial_support k φ).trans hφ')).restrict
  have hb (k) : Integrable (fun z => forward h (F k) z * partialR k w z) (volume.restrict B) :=
    (supported_product (forward_continuous (hF k) hh) (dW k).continuousOn (dS k)).restrict
  change -(∫ z in B, v b z * realOp A φ z) =
    ∫ z in B, ∑ k, forward h (F k) z * partialR k w z
  rw [divergence_pair H.coeff hv hφ hφ',neg_neg,integral_finsetSum _ (fun k _ => ha k),
    integral_finsetSum _ (fun k _ => hb k)]
  apply Finset.sum_congr rfl
  intro k _
  have hp : partialR k φ = fun z => -backward h (partialR k w) z :=
    funext (partial_backward hw k)
  rw [hp]
  exact difference_pair (hF k) (dW k) hh (dS k)

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
