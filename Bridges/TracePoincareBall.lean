module

public import ANNS.ChapterI.BoxFormStokes
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Module

/-!
# The local Poincaré bound for Lemma 2.1

Use the segment from either endpoint to the midpoint. Its affine
dependence on the moving endpoint has scale at least one half.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Poincare
open MeasureTheory Set Metric
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
variable {r : ℕ}


private def line (x y : ANNS.BoxFormStokes.Model r) (t : ℝ) : ANNS.BoxFormStokes.Model r :=
  (1 - t / 2) • x + (t / 2) • y

variable {c x y : ANNS.BoxFormStokes.Model r} {R : ℝ}

private theorem line_closed (hx : x ∈ closedBall c R) (hy : y ∈ closedBall c R)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : line x y t ∈ closedBall c R :=
  (convex_closedBall c R) hx hy (a := 1-t/2) (b := t/2)
    (by linarith [ht.2]) (by linarith [ht.1]) (by ring)

private theorem line_open (hx : x ∈ ball c R) (hy : y ∈ ball c R)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : line x y t ∈ ball c R :=
  (convex_ball c R) hx hy (a := 1-t/2) (b := t/2)
    (by linarith [ht.2]) (by linarith [ht.1]) (by ring)

variable {f : ANNS.BoxFormStokes.Model r → ℝ}

/-- Integrate the derivative along a half segment. -/
private theorem along (hf : ∀ z ∈ closedBall c R, ContDiffAt ℝ ∞ f z)
    (hx : x ∈ closedBall c R) (hy : y ∈ closedBall c R) :
    (f (line x y 1) - f x)^2 ≤
      R^2 * ∫ t in Icc (0:ℝ) 1, ‖fderiv ℝ f (line x y t)‖ ^ 2 := by
  let w := (1/2 : ℝ) • (y-x)
  have hw : ‖w‖ ≤ R := by
    have h := dist_triangle y c x
    rw [dist_comm c x,dist_eq_norm y x] at h
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [mem_closedBall.mp hx,mem_closedBall.mp hy]
  let D := fun t => fderiv ℝ f (line x y t) w
  let A := f (line x y 1) - f x
  have hd : ContinuousOn (fun t => fderiv ℝ f (line x y t)) (Icc (0:ℝ) 1) := by
    have h : ContinuousOn (fderiv ℝ f) (closedBall c R) := fun z hz =>
      ((hf z hz).continuousAt_fderiv (by simp)).continuousWithinAt
    have hl : Continuous (line x y) := by unfold line; fun_prop
    exact h.comp hl.continuousOn fun _ ht => line_closed hx hy ht
  have hc : ContinuousOn D (Icc (0:ℝ) 1) := hd.clm_apply continuousOn_const
  have he : (∫ t in Icc (0:ℝ) 1, D t) = A := by
    have hp : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (f ∘ line x y) (D t) t := by
      rw [uIcc_of_le zero_le_one]
      intro t ht
      have hl : HasDerivAt (line x y) w t := by
        have h := (hasDerivAt_id' t).div_const (2:ℝ)
        have eq : w = -(1/2:ℝ) • x + (1/2:ℝ) • y := by unfold w; module
        rw [eq]
        exact ((h.const_sub 1).smul_const x).add (h.smul_const y)
      exact ((hf _ (line_closed hx hy ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hl
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hp
      (hc.intervalIntegrable_of_Icc zero_le_one)
    rw [intervalIntegral.integral_of_le zero_le_one] at hh
    rw [integral_Icc_eq_integral_Ioc,hh,Function.comp_apply,Function.comp_apply,
        show line x y 0 = x by simp [line]]
  have hdint := hc.integrableOn_compact (μ := volume) isCompact_Icc
  have hi : IntegrableOn (fun _ : ℝ => A^2) (Icc (0:ℝ) 1) volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hg := (hd.norm.pow 2).integrableOn_compact (μ := volume) isCompact_Icc
  have hb := setIntegral_mono_on ((hdint.const_mul (2*A)).sub hi)
    (hg.const_mul (R^2)) measurableSet_Icc (fun t _ => by
      change 2*A*D t - A^2 ≤ R^2 * ‖fderiv ℝ f (line x y t)‖ ^ 2
      have hD : ‖D t‖ ≤ ‖fderiv ℝ f (line x y t)‖ * R :=
        ((fderiv ℝ f (line x y t)).le_opNorm w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
      have hs := pow_le_pow_left₀ (norm_nonneg _) hD 2
      rw [Real.norm_eq_abs,sq_abs, mul_pow] at hs
      nlinarith [sq_nonneg (A-D t)])
  simp only [Pi.sub_apply,Pi.pow_apply] at hb
  rw [integral_sub (hdint.const_mul (2*A)) hi,integral_const_mul,he,
    setIntegral_const,Real.volume_real_Icc,smul_eq_mul,integral_const_mul] at hb
  norm_num at hb
  change A^2 ≤ _
  linarith

private theorem scaled (hy : y ∈ ball c R) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {G : ANNS.BoxFormStokes.Model r → ℝ} (hg : IntegrableOn G (ball c R) volume) (hgn : ∀ z, 0 ≤ G z) :
    (∫ x in ball c R, G (line x y t)) ≤
      2 ^ Module.finrank ℝ (ANNS.BoxFormStokes.Model r) * ∫ x in ball c R, G x := by
  let H := (ball c R).indicator G
  have H0 : ∀ z, 0 ≤ H z := by
    intro z
    by_cases hz : z ∈ ball c R
    · simpa [H,hz] using hgn z
    · simp [H,hz]
  let a := 1-t/2
  let b := (t/2) • y
  have ha : 0 < a := by unfold a; linarith [ht.2]
  have hi : Integrable (fun z => H (a • z + b)) volume :=
    (integrable_comp_smul_iff volume (fun z => H (z + b)) ha.ne').mpr
      ((hg.integrable_indicator measurableSet_ball).comp_add_right b)
  have hs : a⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ ha]; unfold a; linarith [ht.2]
  calc
    _ = ∫ x in ball c R, H (a • x + b) := setIntegral_congr_fun measurableSet_ball fun x hx =>
      (indicator_of_mem (line_open hx hy ht) G).symm
    _ ≤ ∫ x, H (a • x + b) := setIntegral_le_integral hi (.of_forall fun _ => H0 _)
    _ = (a ^ Module.finrank ℝ (ANNS.BoxFormStokes.Model r))⁻¹ * ∫ x in ball c R, G x := by
      rw [Measure.integral_comp_smul_of_nonneg volume (fun z => H (z+b)) a (hR := ha.le),
        integral_add_right_eq_self,smul_eq_mul]
      unfold H
      rw [integral_indicator measurableSet_ball]
    _ ≤ _ := by
      rw [← inv_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs _)
        (integral_nonneg hgn)

private theorem on_ball {F : ANNS.BoxFormStokes.Model r → ℝ} (hf : ContinuousOn F (closedBall c R)) :
    IntegrableOn F (ball c R) volume :=
  (hf.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

private theorem half (hf : ∀ z ∈ closedBall c R, ContDiffAt ℝ ∞ f z)
    (hy : y ∈ ball c R) :
    (∫ x in ball c R, (f (line x y 1) - f x)^2) ≤
      R^2 * (2 ^ Module.finrank ℝ (ANNS.BoxFormStokes.Model r) * ∫ x in ball c R, ‖fderiv ℝ f x‖ ^ 2) := by
  let G := fun x => ‖fderiv ℝ f x‖ ^ 2
  have hc : ContinuousOn f (closedBall c R) := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hcG : ContinuousOn G (closedBall c R) :=
    fun z hz => (((hf z hz).continuousAt_fderiv (by simp)).norm.pow 2).continuousWithinAt
  have hy' := ball_subset_closedBall hy
  have hi : IntegrableOn (fun x => (f (line x y 1) - f x)^2) (ball c R) volume := by
    have hl : Continuous (fun x => line x y 1) := by unfold line; fun_prop
    exact on_ball (((hc.comp hl.continuousOn (fun _ hx => line_closed hx hy' ⟨zero_le_one,le_rfl⟩)).sub hc).pow 2)
  let H := fun x t => G (line x y t)
  have hH : Integrable (Function.uncurry H)
      ((volume.restrict (ball c R)).prod (volume.restrict (Icc (0:ℝ) 1))) := by
    have hl : Continuous (fun z : (ANNS.BoxFormStokes.Model r) × ℝ => line z.1 y z.2) := by unfold line; fun_prop
    have h : ContinuousOn (Function.uncurry H) ((closedBall c R) ×ˢ (Icc (0:ℝ) 1)) :=
      hcG.comp hl.continuousOn (fun _ h => line_closed h.1 hy' h.2)
    rw [Measure.prod_restrict]
    exact (h.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set
      (prod_mono ball_subset_closedBall Subset.rfl)
  calc
    _ ≤ ∫ x in ball c R, R^2 * ∫ t in Icc (0:ℝ) 1, H x t :=
      setIntegral_mono_on hi (hH.integral_prod_left.const_mul (R^2)) measurableSet_ball
        fun _ hx => along hf (ball_subset_closedBall hx) hy'
    _ = R^2 * ∫ t in Icc (0:ℝ) 1, ∫ x in ball c R, H x t := by
      rw [integral_const_mul,integral_integral_swap hH]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      let M := 2 ^ Module.finrank ℝ (ANNS.BoxFormStokes.Model r) * ∫ x in ball c R, G x
      have hm : IntegrableOn (fun _ : ℝ => M) (Icc (0:ℝ) 1) volume :=
        continuousOn_const.integrableOn_compact isCompact_Icc
      calc
        _ ≤ ∫ _ in Icc (0:ℝ) 1, M := setIntegral_mono_on hH.integral_prod_right hm
          measurableSet_Icc fun _ ht => scaled hy ht (on_ball hcG) (fun _ => sq_nonneg _)
        _ = M := by rw [setIntegral_const, Real.volume_real_Icc,smul_eq_mul]; norm_num

private theorem ball_prod (F : ANNS.BoxFormStokes.Model r × ANNS.BoxFormStokes.Model r → ℝ)
    (h : ContinuousOn F (closedBall c R ×ˢ closedBall c R)) :
    Integrable F ((volume.restrict (ball c R)).prod (volume.restrict (ball c R))) := by
  rw [Measure.prod_restrict]
  exact (h.integrableOn_compact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).mono_set
    (prod_mono ball_subset_closedBall ball_subset_closedBall)

private theorem difference_integrable (hc : ContinuousOn f (closedBall c R)) :
    Integrable (fun z => (f z.1 - f z.2)^2)
      ((volume.restrict (ball c R)).prod (volume.restrict (ball c R))) := by
  have hx : ContinuousOn (f ∘ Prod.fst) (closedBall c R ×ˢ closedBall c R) :=
    hc.comp continuous_fst.continuousOn fun _ h => h.1
  exact ball_prod _ ((hx.sub (hc.comp continuous_snd.continuousOn fun _ h => h.2)).pow 2)

/-- The local Euclidean inequality in double integral form, before
comparing the density and metric on a chart of the auxiliary domain. -/
theorem ball (c : ANNS.BoxFormStokes.Model r) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ANNS.BoxFormStokes.Model r → ℝ),
      (∀ z ∈ closedBall c R, ContDiffAt ℝ ∞ f z) →
      (∫ x in Metric.ball c R, ∫ y in Metric.ball c R, (f x - f y)^2) ≤
        C * ∫ x in Metric.ball c R, ‖fderiv ℝ f x‖ ^ 2 := by
  let B := Metric.ball c R
  let μ := volume.restrict B
  let K := (2:ℝ) ^ Module.finrank ℝ (ANNS.BoxFormStokes.Model r)
  have hk : 0 ≤ K := by unfold K; positivity
  have hm : 0 ≤ volume.real B := measureReal_nonneg
  refine ⟨4 * volume.real B * R^2 * K, by positivity, fun f hf => ?_⟩
  let D := fun z : ANNS.BoxFormStokes.Model r × ANNS.BoxFormStokes.Model r => (f z.1 - f z.2)^2
  let H := fun z : ANNS.BoxFormStokes.Model r × ANNS.BoxFormStokes.Model r => (f (line z.1 z.2 1) - f z.1)^2
  let G := ∫ x in B, ‖fderiv ℝ f x‖ ^ 2
  have hc : ContinuousOn f (closedBall c R) := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hx : ContinuousOn (f ∘ Prod.fst) (closedBall c R ×ˢ closedBall c R) :=
    hc.comp continuous_fst.continuousOn fun _ h => h.1
  have hD : Integrable D (μ.prod μ) :=
    difference_integrable hc
  have hH : Integrable H (μ.prod μ) := by
    have hl : Continuous (fun z : ANNS.BoxFormStokes.Model r × ANNS.BoxFormStokes.Model r =>
        line z.1 z.2 1) := by unfold line; fun_prop
    have hs : MapsTo (fun z => line z.1 z.2 1) (closedBall c R ×ˢ closedBall c R)
        (closedBall c R) := fun _ h => line_closed h.1 h.2 ⟨zero_le_one,le_rfl⟩
    exact ball_prod H (((hc.comp hl.continuousOn hs).sub hx).pow 2)
  have hmid (z : ANNS.BoxFormStokes.Model r × ANNS.BoxFormStokes.Model r) : D z ≤ 2 * H z + 2 * H z.swap := by
    have he : line z.2 z.1 1 = line z.1 z.2 1 := by unfold line; module
    change (f z.1 - f z.2)^2 ≤
      2 * (f (line z.1 z.2 1) - f z.1)^2 + 2 * (f (line z.2 z.1 1) - f z.2)^2
    rw [he]
    nlinarith [sq_nonneg (2 * f (line z.1 z.2 1) - f z.1 - f z.2)]
  have hhalf : (∫ z, H z ∂μ.prod μ) ≤ volume.real B * (R^2 * (K * G)) := by
    rw [integral_prod_symm _ hH]
    have hconst : IntegrableOn (fun _ : ANNS.BoxFormStokes.Model r => R^2 * (K * G)) B volume :=
      on_ball continuousOn_const
    calc
      _ ≤ ∫ _ in B, R^2 * (K * G) := setIntegral_mono_on hH.integral_prod_right hconst
        measurableSet_ball fun _ hy => half hf hy
      _ = _ := by rw [setIntegral_const,smul_eq_mul]
  calc
    _ = ∫ z, D z ∂μ.prod μ := (integral_prod _ hD).symm
    _ ≤ ∫ z, 2 * H z + 2 * H z.swap ∂μ.prod μ :=
      integral_mono hD ((hH.const_mul 2).add (hH.swap.const_mul 2)) hmid
    _ = 4 * ∫ z, H z ∂μ.prod μ := by
      have hs : Integrable (fun z => H z.swap) (μ.prod μ) := hH.swap
      rw [integral_add (hH.const_mul 2) (hs.const_mul 2),integral_const_mul,integral_const_mul,
        integral_prod_swap]
      ring
    _ ≤ 4 * (volume.real B * (R^2 * (K * G))) := by gcongr
    _ = 4 * volume.real B * R^2 * K * G := by ring

/-- Select a single constant on each ball by averaging in one variable. -/
theorem centered_ball (c : ANNS.BoxFormStokes.Model r) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ANNS.BoxFormStokes.Model r → ℝ),
      (∀ x ∈ closedBall c R, ContDiffAt ℝ ∞ f x) →
      ∃ a : ℝ, (∫ x in Metric.ball c R, (f x - a)^2) ≤
        C * ∫ x in Metric.ball c R, ‖fderiv ℝ f x‖ ^ 2 := by
  obtain ⟨C,hC,h⟩ := ball c hR
  let B := Metric.ball c R
  have hm : 0 < volume.real B :=
    ENNReal.toReal_pos (measure_ball_pos volume c hR).ne' measure_ball_lt_top.ne
  refine ⟨C / volume.real B, by positivity, fun f hf => ?_⟩
  let D := fun x => ∫ y in B, (f x - f y)^2
  let G := ∫ x in B, ‖fderiv ℝ f x‖ ^ 2
  let L := C / volume.real B * G
  by_contra! hfail
  have hpos (x) : 0 < D x - L := by
    rw [sub_pos]
    have hh := hfail (f x)
    simp_rw [sub_sq_comm (f _) (f x)] at hh
    exact hh
  have hc : ContinuousOn f (closedBall c R) := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hi : IntegrableOn D B volume := (difference_integrable hc).integral_prod_left
  have hj : IntegrableOn (fun _ => L) B volume := on_ball continuousOn_const
  have hp : 0 < ∫ x in B, D x - L :=
    (integral_pos_iff_support_of_nonneg (f := fun x => D x - L)
      (fun x => (hpos x).le) (hi.sub hj)).mpr (by
        rw [Function.support_eq_univ (fun x => (hpos x).ne'), Measure.restrict_apply_univ]
        exact measure_ball_pos volume c hR)
  have he : volume.real B * L = C * G := by
    unfold L
    field_simp
  rw [integral_sub hi hj,setIntegral_const,smul_eq_mul,he,sub_pos] at hp
  exact hp.not_ge (h f hf)

end DivisorNeighborhoods.Trace.Poincare
