module

public import Bridges.TraceGTTangentialV7
public import Bridges.TraceGTWeakV7

/-!
# L² estimates for translations and differences in the chart of Lemma 2.3

The segment joining a point of the smaller ball to its translate stays
inside the full ball. Average its directional derivative before integrating
over the starting point. The constant is uniform over the Dirichlet
approximants and over all the tangential steps used in the tests.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory _root_.Metric
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {r : ℕ} {i : Fin (r+1)} {p : Box r} {R : ℝ}
    {A : Fin (r+1) → Fin (r+1) → Box r → ℝ} {g : Box r → ℝ}
    {v : ℕ → Box r → ℝ} {u : Box r → ℝ} {h : Box r}

private theorem translate_mem {z : Box r} (hz : z ∈ closedBall p (R/2))
    (hh : ‖h‖ < R/4) : z + h ∈ ball p R := by
  rw [mem_closedBall] at hz
  rw [mem_ball]
  apply lt_of_le_of_lt (dist_triangle (z+h) z p)
  rw [dist_comm (z+h) z,dist_self_add_right]
  linarith [norm_nonneg h]

private theorem step_lt (hh : ‖h‖ < R/4) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖t • h‖ < R/4 := by
  rw [norm_smul,Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans_lt hh

private theorem ball_integrable {f : Box r → ℝ} (hf : ContinuousOn f (closedBall p R)) :
    IntegrableOn f (ball p R) volume :=
  (hf.integrableOn_compact (isCompact_closedBall p R)).mono_set ball_subset_closedBall

/-- Translate on the smaller ball and compare using Haar invariance. -/
theorem translated_integral_le {F : Box r → ℝ} (hc : ContinuousOn F (closedBall p R))
    (hn : ∀ z ∈ closedBall p R, 0 ≤ F z) (hh : ‖h‖ < R/4) :
    (∫ z in ball p (R/2), F (z+h)) ≤ ∫ z in ball p R, F z := by
  let G := (ball p R).indicator F
  have hi : Integrable G volume := (ball_integrable hc).integrable_indicator measurableSet_ball
  have hG (z) : 0 ≤ G z := by
    by_cases hz : z ∈ ball p R
    · simpa only [G,indicator_of_mem hz] using hn z (ball_subset_closedBall hz)
    simp only [G,indicator_of_notMem hz,le_refl]
  calc
    _ = ∫ z in ball p (R/2), G (z+h) := setIntegral_congr_fun measurableSet_ball
      fun z hz => (indicator_of_mem (translate_mem (ball_subset_closedBall hz) hh) F).symm
    _ ≤ ∫ z, G (z+h) := setIntegral_le_integral (hi.comp_add_right h)
      (Eventually.of_forall fun _ => hG _)
    _ = _ := by rw [integral_add_right_eq_self]; exact integral_indicator measurableSet_ball

variable {f : Box r → ℝ}

private theorem along_shift (hf : ∀ z ∈ closedBall p R, ContDiffAt ℝ ∞ f z)
    {z : Box r} (hz : z ∈ closedBall p (R/2)) (hh : ‖h‖ < R/4) :
    (forward h f z)^2 ≤ ∫ t in Icc (0:ℝ) 1, ‖fderiv ℝ f (z + t • h)‖^2 := by
  by_cases h0 : h = 0
  · simp only [h0,forward,add_zero,sub_self,zero_div,zero_pow (by decide : 2 ≠ 0)]
    exact integral_nonneg fun _ => sq_nonneg _
  let L := fun t : ℝ => z + t • h
  let W := fun t => fderiv ℝ f (L t) h
  let D := fun t => W t / ‖h‖
  let a := forward h f z
  have hl (t) (ht : t ∈ Icc (0:ℝ) 1) : L t ∈ closedBall p R :=
    ball_subset_closedBall (translate_mem hz (step_lt hh ht))
  have hd : ContinuousOn (fun t => fderiv ℝ f (L t)) (Icc (0:ℝ) 1) :=
    fun t ht => (((hf _ (hl t ht)).continuousAt_fderiv (by simp)).comp
      (show Continuous L from by unfold L; fun_prop).continuousAt).continuousWithinAt
  have hw : ContinuousOn W (Icc (0:ℝ) 1) := hd.clm_apply continuousOn_const
  have he : (∫ t in Icc (0:ℝ) 1, D t) = a := by
    have hder : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (f ∘ L) (W t) t := by
      rw [uIcc_of_le zero_le_one]
      intro t ht
      have hL : HasDerivAt L h t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const h).const_add z
      exact ((hf _ (hl t ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hL
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (hw.intervalIntegrable_of_Icc zero_le_one)
    rw [intervalIntegral.integral_of_le zero_le_one] at hft
    unfold D
    rw [integral_div,integral_Icc_eq_integral_Ioc,hft]
    simp [L,a,forward]
  have hi := (hw.div_const ‖h‖).integrableOn_compact (μ := volume) isCompact_Icc
  have hj : IntegrableOn (fun _ : ℝ => a^2) (Icc (0:ℝ) 1) volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hg := (hd.norm.pow 2).integrableOn_compact (μ := volume) isCompact_Icc
  have hb := setIntegral_mono_on ((hi.const_mul (2*a)).sub hj) hg measurableSet_Icc
    (fun t _ => by
      change 2*a*D t - a^2 ≤ ‖fderiv ℝ f (L t)‖ ^ 2
      have hD : ‖D t‖ ≤ ‖fderiv ℝ f (L t)‖ := by
        rw [show D t = W t / ‖h‖ from rfl,norm_div,Real.norm_of_nonneg (norm_nonneg h),
          div_le_iff₀ (norm_pos_iff.mpr h0)]
        exact (fderiv ℝ f (L t)).le_opNorm h
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hD 2
      rw [Real.norm_eq_abs,sq_abs] at hsq
      nlinarith [sq_nonneg (a-D t)])
  change (∫ t in Icc (0:ℝ) 1, 2*a*D t - a^2) ≤ _ at hb
  rw [integral_sub (hi.const_mul (2*a)) hj,integral_const_mul,he,
    setIntegral_const,Real.volume_real_Icc,smul_eq_mul] at hb
  norm_num at hb
  change a^2 ≤ ∫ t in Icc (0:ℝ) 1, ‖fderiv ℝ f (L t)‖^2
  linarith

/-- Integrating the segment estimate costs no factor depending on
the size of the step. -/
theorem forward_integral_le (hf : ∀ z ∈ closedBall p R, ContDiffAt ℝ ∞ f z)
    (hh : ‖h‖ < R/4) :
    (∫ z in ball p (R/2), (forward h f z)^2) ≤ ∫ z in ball p R, ‖fderiv ℝ f z‖^2 := by
  let G := fun z => ‖fderiv ℝ f z‖^2
  let J := fun z (t : ℝ) => G (z + t • h)
  have hG : ContinuousOn G (closedBall p R) :=
    fun z hz => (((hf _ hz).continuousAt_fderiv (by simp)).norm.pow 2).continuousWithinAt
  have hi : IntegrableOn (fun z => (forward h f z)^2) (ball p (R/2)) volume := by
    have hc : ContinuousOn f (closedBall p R) :=
      fun z hz => (hf z hz).continuousAt.continuousWithinAt
    have hs : ContinuousOn (fun z => f (z + h)) (closedBall p (R/2)) :=
      hc.comp (continuous_id.add continuous_const).continuousOn
        (fun _ hz => ball_subset_closedBall (translate_mem hz hh))
    have ha : R/2 ≤ R := by linarith [norm_nonneg h]
    exact ball_integrable (((hs.sub (hc.mono (closedBall_subset_closedBall ha))).div_const _).pow 2)
  have hJ : Integrable (Function.uncurry J)
      ((volume.restrict (ball p (R/2))).prod (volume.restrict (Icc (0:ℝ) 1))) := by
    have hl : Continuous (fun z : Box r × ℝ => z.1 + z.2 • h) := by fun_prop
    have hc : ContinuousOn (Function.uncurry J) (closedBall p (R/2) ×ˢ Icc (0:ℝ) 1) :=
      hG.comp hl.continuousOn fun _ hz =>
        ball_subset_closedBall (translate_mem hz.1 (step_lt hh hz.2))
    rw [Measure.prod_restrict]
    exact (hc.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set
      (prod_mono ball_subset_closedBall Subset.rfl)
  let M := ∫ z in ball p R, G z
  have hm : IntegrableOn (fun _ : ℝ => M) (Icc (0:ℝ) 1) volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  calc
    _ ≤ ∫ z in ball p (R/2), ∫ t in Icc (0:ℝ) 1, J z t :=
      setIntegral_mono_on hi hJ.integral_prod_left measurableSet_ball
        (fun _ hz => along_shift hf (ball_subset_closedBall hz) hh)
    _ = ∫ t in Icc (0:ℝ) 1, ∫ z in ball p (R/2), J z t := integral_integral_swap hJ
    _ ≤ ∫ _ in Icc (0:ℝ) 1, M := setIntegral_mono_on hJ.integral_prod_right hm
      measurableSet_Icc fun _ ht => translated_integral_le hG (fun _ _ => sq_nonneg _) (step_lt hh ht)
    _ = M := by rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul]; norm_num

variable (H : HalfBallProblem i p R A g v u)
include H

private theorem gradient_comparison (a b : ℕ) :
    (∫ z in ball p R, ‖fderiv ℝ (v a) z‖^2) ≤
      2 * (∫ z in ball p R, ‖fderiv ℝ (v a - v b) z‖^2) +
      2 * (∫ z in ball p R, ‖fderiv ℝ (v b) z‖^2) := by
  have hi {F : Box r → ℝ} (hF : ∀ z ∈ closedBall p R, ContDiffAt ℝ ∞ F z) :
      IntegrableOn (fun z => ‖fderiv ℝ F z‖^2) (ball p R) volume :=
    ball_integrable fun z hz => (((hF z hz).continuousAt_fderiv
      (by simp)).norm.pow 2).continuousWithinAt
  have hsub := hi (F := v a - v b) (fun z hz => (H.smooth a z hz).sub (H.smooth b z hz))
  have hb := hi (H.smooth b)
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hsub.const_mul 2) (hb.const_mul 2)]
  apply setIntegral_mono_on (hi (H.smooth a)) ((hsub.const_mul 2).add (hb.const_mul 2))
    measurableSet_ball
  intro z hz
  have hd (c) := (H.smooth c z (ball_subset_closedBall hz)).differentiableAt (by simp)
  rw [Pi.add_apply,fderiv_sub (hd a) (hd b)]
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_le_norm_sub_add (fderiv ℝ (v a) z) (fderiv ℝ (v b) z)) 2
  nlinarith [sq_nonneg (‖fderiv ℝ (v a) z - fderiv ℝ (v b) z‖ - ‖fderiv ℝ (v b) z‖)]

/-- A common L² bound on the gradients and the normalized differences
of the entire sequence, including the initial finite set of tests. -/
theorem uniform_shift_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a, (∫ z in ball p R, ‖fderiv ℝ (v a) z‖^2) ≤ K ∧
      ∀ h : Box r, ‖h‖ < R/4 → (∫ z in ball p (R/2), (forward h (v a) z)^2) ≤ K := by
  let G := fun a => ∫ z in ball p R, ‖fderiv ℝ (v a) z‖^2
  obtain ⟨q,hq⟩ := eventually_atTop.mp (H.energy.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨M,hM⟩ := ((finite_Iic q.1).image G).bddAbove
  let K := max M (2 + 2 * G q.2)
  have hG (a : ℕ) : G a ≤ K := by
    rcases le_total a q.1 with ha | ha
    · exact (hM (mem_image_of_mem G ha)).trans (le_max_left _ _)
    refine (H.gradient_comparison a q.2).trans (le_trans ?_ (le_max_right _ _))
    have hb : (∫ z in ball p R, ‖fderiv ℝ (v a - v q.2) z‖^2) < 1 :=
      hq (a,q.2) ⟨ha,le_rfl⟩
    unfold G
    linarith
  have h0 : 0 ≤ G 0 := integral_nonneg fun _ => sq_nonneg _
  exact ⟨K,h0.trans (hG 0),fun a => ⟨hG a,fun _ hh =>
    (forward_integral_le (H.smooth a) hh).trans (hG a)⟩⟩

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
