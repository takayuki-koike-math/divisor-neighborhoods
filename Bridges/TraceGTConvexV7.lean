module

public import Bridges.TraceGTWeakV7

/-!
# Strong graph approximation from a bounded gradient in Lemma 2.3

For decreasing convex classes of smooth functions converging to the specified
scalar limit, minimize the sum of the squared coordinate derivative norms up
to an error tending to zero. The midpoint identity makes these gradients
Cauchy. Passing to a subsequence recovers almost everywhere convergence.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Divergence
open scoped ContDiff InnerProductSpace Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {r : ℕ} {i : Fin (r+1)} {p : Box r} {R : ℝ}

local notation "B" => Metric.ball p R
local notation "K" => Metric.closedBall p R
local notation "μB" => volume.restrict (Metric.ball p R)
local notation "basis" => Pi.basisFun ℝ (Fin (r+1))

private theorem minimizing_sequence {X : Type*} {S : ℕ → Set X}
    {D : X → ℝ} {E : X → X → ℝ} {C M : ℝ}
    (hs : Antitone S) (hd : ∀ x, 0 ≤ D x) (he : ∀ x y, 0 ≤ E x y)
    (hc : 0 ≤ C) (hm : ∀ n, ∃ x ∈ S n, D x ≤ M)
    (hmid : ∀ n, ∀ x ∈ S n, ∀ y ∈ S n, ∃ z ∈ S n,
      E x y ≤ C * (2 * D x + 2 * D y - 4 * D z)) :
    ∃ v : ℕ → X, (∀ n, v n ∈ S n) ∧
      Tendsto (fun q : ℕ × ℕ => E (v q.1) (v q.2)) atTop (𝓝 0) := by
  let d := fun n => sInf (D '' S n)
  have hne (n) : (D '' S n).Nonempty := by
    obtain ⟨x,hx,_⟩ := hm n
    exact ⟨D x,mem_image_of_mem D hx⟩
  have hl (n) : BddBelow (D '' S n) := ⟨0,by rintro _ ⟨x,_,rfl⟩; exact hd x⟩
  have hu : BddAbove (range d) := by
    refine ⟨M,?_⟩
    rintro _ ⟨n,rfl⟩
    obtain ⟨x,hx,h⟩ := hm n
    exact (csInf_le (hl n) (mem_image_of_mem D hx)).trans h
  have hmon : Monotone d := fun a b hab =>
    csInf_le_csInf (hl a) (hne b) (image_mono (hs hab))
  have ht := tendsto_atTop_ciSup hmon hu
  have ha (n : ℕ) : ∃ x ∈ S n, D x ≤ d n + 1 / ((n : ℝ) + 1) := by
    obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := exists_lt_of_csInf_lt (hne n)
      (show d n < d n + 1 / ((n : ℝ) + 1) from lt_add_of_pos_right _ (by positivity))
    exact ⟨x,hx,h.le⟩
  choose v hv hv' using ha
  have ht' : Tendsto (fun n => D (v n)) atTop (𝓝 (⨆ n, d n)) := by
    have hp := ht.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at hp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht hp
      (fun n => csInf_le (hl n) (mem_image_of_mem D (hv n))) hv'
  have h₁ : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have h₂ : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have h₀ : Tendsto (fun q : ℕ × ℕ => min q.1 q.2) atTop atTop := by
    exact tendsto_atTop.2 fun n => (eventually_ge_atTop (n,n)).mono
      (fun _ h => le_min h.1 h.2)
  have hlim := ((((ht'.comp h₁).const_mul 2).add ((ht'.comp h₂).const_mul 2)).sub
    ((ht.comp h₀).const_mul 4)).const_mul C
  rw [show C * (2 * (⨆ n, d n) + 2 * (⨆ n, d n) - 4 * (⨆ n, d n)) = 0 by ring] at hlim
  refine ⟨v,hv,squeeze_zero (fun _ => he _ _) ?_ hlim⟩
  intro q
  obtain ⟨z,hz,hz'⟩ := hmid (min q.1 q.2) _ (hs (min_le_left _ _) (hv q.1))
    _ (hs (min_le_right _ _) (hv q.2))
  exact hz'.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (csInf_le (hl _) (mem_image_of_mem D hz))
      (by norm_num : (0:ℝ) ≤ 4)) _) hc)

private def square (L : Box r →L[ℝ] ℝ) : ℝ := ∑ j, (L (basis j))^2

private theorem square_upper (L : Box r →L[ℝ] ℝ) :
    square L ≤ ((r : ℝ)+1) * ‖L‖^2 := by
  have h (j) : |L (basis j)| ≤ ‖L‖ := by
    simpa only [Pi.basisFun_apply,Pi.norm_single,norm_one,mul_one,Real.norm_eq_abs]
      using L.le_opNorm (basis j)
  calc
    _ ≤ ∑ _ : Fin (r+1), ‖L‖^2 := Finset.sum_le_sum fun j _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h j) 2
    _ = _ := by simp

private theorem square_lower (L : Box r →L[ℝ] ℝ) :
    ‖L‖^2 ≤ ((r : ℝ)+1) * square L := by
  have h : ‖L‖ ≤ ∑ j, ‖L (basis j)‖ := by
    apply L.opNorm_le_bound (by positivity)
    intro x
    have hx := congrArg L ((basis).sum_repr x)
    rw [map_sum] at hx
    rw [← hx,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [map_smul,Pi.basisFun_repr,norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  simpa [square,Real.norm_eq_abs] using Finset.sum_mul_sq_le_sq_mul_sq
    Finset.univ (fun _ : Fin (r+1) => (1:ℝ)) (fun j => ‖L (basis j)‖)

section
variable (p R)

private def Smooth (f : Box r → ℝ) : Prop :=
  ∀ z ∈ K, ContDiffAt ℝ ∞ f z

private def Vanishes (i : Fin (r+1)) (f : Box r → ℝ) : Prop :=
  ∀ z ∈ B, z i ≤ 0 → f =ᶠ[𝓝 z] 0

private def coordEnergy (f : Box r → ℝ) :=
  ∫ z in B, square (fderiv ℝ f z)

private def fullEnergy (f : Box r → ℝ) :=
  ∫ z in B, ‖fderiv ℝ f z‖^2

end

private def mid (f g : Box r → ℝ) := ((1:ℝ)/2) • (f + g)

variable {f g b : Box r → ℝ}

private theorem smooth_mid (hf : Smooth p R f) (hg : Smooth p R g) :
    Smooth p R (mid f g) :=
  fun z hz => ((hf z hz).add (hg z hz)).const_smul ((1:ℝ)/2)

private theorem vanishes_mid (hf : Vanishes p R i f) (hg : Vanishes p R i g) :
    Vanishes p R i (mid f g) := by
  intro z hz hi
  filter_upwards [hf z hz hi,hg z hz hi] with y hy hy'
  simp [mid,hy,hy']

private theorem smooth_mem (hf : Smooth p R f) : MemLp f 2 μB := by
  have hc : ContinuousOn f K := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  exact (memLp_two_iff_integrable_sq ((hc.mono Metric.ball_subset_closedBall).aestronglyMeasurable
    measurableSet_ball)).mpr (((hc.pow 2).integrableOn_compact
      (isCompact_closedBall p R)).mono_set Metric.ball_subset_closedBall)

private theorem coord_integrable (hf : Smooth p R f) :
    IntegrableOn (fun z => square (fderiv ℝ f z)) B volume := by
  have hc : ContinuousOn (fun z => square (fderiv ℝ f z)) K := by
    unfold square
    apply continuousOn_finsetSum
    intro j _ z hz
    exact ((((hf z hz).continuousAt_fderiv (by simp)).clm_apply
      continuousAt_const).pow 2).continuousWithinAt
  exact (hc.integrableOn_compact (isCompact_closedBall p R)).mono_set
    Metric.ball_subset_closedBall

private theorem full_integrable (hf : Smooth p R f) :
    IntegrableOn (fun z => ‖fderiv ℝ f z‖^2) B volume := by
  have hc : ContinuousOn (fun z => ‖fderiv ℝ f z‖^2) K := fun z hz =>
    (((hf z hz).continuousAt_fderiv (by simp)).norm.pow 2).continuousWithinAt
  exact (hc.integrableOn_compact (isCompact_closedBall p R)).mono_set
    Metric.ball_subset_closedBall

private theorem compare_upper (hf : Smooth p R f) :
    coordEnergy p R f ≤ ((r : ℝ)+1) * fullEnergy p R f := by
  unfold fullEnergy coordEnergy
  rw [← integral_const_mul]
  exact integral_mono (coord_integrable hf) ((full_integrable hf).const_mul _)
    (fun _ => square_upper _)

private theorem compare_lower (hf : Smooth p R f) :
    fullEnergy p R f ≤ ((r : ℝ)+1) * coordEnergy p R f := by
  unfold fullEnergy coordEnergy
  rw [← integral_const_mul]
  exact integral_mono (full_integrable hf) ((coord_integrable hf).const_mul _)
    (fun _ => square_lower _)

private theorem midpoint_identity (hf : Smooth p R f) (hg : Smooth p R g) :
    coordEnergy p R (f - g) =
      2 * coordEnergy p R f + 2 * coordEnergy p R g - 4 * coordEnergy p R (mid f g) := by
  have h₁ := (coord_integrable hf).const_mul 2
  have h₂ := (coord_integrable hg).const_mul 2
  have h₃ := (coord_integrable (smooth_mid hf hg)).const_mul 4
  unfold coordEnergy
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_add h₁ h₂]
  erw [← integral_sub (h₁.add h₂) h₃]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  have h := (hf z (Metric.ball_subset_closedBall hz)).differentiableAt (by simp)
  have h' := (hg z (Metric.ball_subset_closedBall hz)).differentiableAt (by simp)
  simp only [mid,Pi.add_apply,fderiv_const_smul (h.add h'),fderiv_add h h',
    fderiv_sub h h',square,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [sub_apply,add_apply,
    smul_apply,smul_eq_mul]
  ring

private theorem mid_error (hf : Smooth p R f) (hg : Smooth p R g) (hb : MemLp b 2 μB)
    {ε : ℝ} (hf' : (∫ z in B, (f z - b z)^2) ≤ ε)
    (hg' : (∫ z in B, (g z - b z)^2) ≤ ε) :
    (∫ z in B, (mid f g z - b z)^2) ≤ ε := by
  have h₁ : Integrable (fun z => (f z - b z)^2) μB :=
    ((smooth_mem hf).sub hb).integrable_sq
  have h₂ : Integrable (fun z => (g z - b z)^2) μB :=
    ((smooth_mem hg).sub hb).integrable_sq
  have h₃ : Integrable (fun z => (mid f g z - b z)^2) μB :=
    ((smooth_mem (smooth_mid hf hg)).sub hb).integrable_sq
  suffices h : 2 * (∫ z in B, (mid f g z - b z)^2) ≤
      (∫ z in B, (f z - b z)^2) + ∫ z in B, (g z - b z)^2 by linarith
  rw [← integral_const_mul,← integral_add h₁ h₂]
  apply integral_mono (h₃.const_mul _) (h₁.add h₂)
  intro z
  simp only [mid,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  nlinarith [sq_nonneg (f z - g z)]

private theorem sq_dist (hf : MemLp f 2 μB) (hg : MemLp g 2 μB) :
    dist (hf.toLp _) (hg.toLp _) ^ 2 = ∫ z in B, (f z - g z)^2 := by
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp _) (hg.toLp _),hf.coeFn_toLp,hg.coeFn_toLp]
    with z hz he he'
  rw [hz,Pi.sub_apply,he,he',real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

private theorem convex_approximation (hb : MemLp b 2 μB) {w : ℕ → Box r → ℝ}
    (hs : ∀ a, Smooth p R (w a)) (hz : ∀ a, Vanishes p R i (w a))
    (ht : Tendsto (fun a => ∫ z in B, (w a z - b z)^2) atTop (𝓝 0))
    {C : ℝ} (hc : ∀ a, fullEnergy p R (w a) ≤ C) :
    ∃ v : ℕ → Box r → ℝ, ∃ hv : ∀ a, Smooth p R (v a),
      (∀ a, Vanishes p R i (v a)) ∧
      Tendsto (fun a => (smooth_mem (hv a)).toLp _) atTop (𝓝 (hb.toLp _)) ∧
      Tendsto (fun q : ℕ × ℕ => fullEnergy p R (v q.1 - v q.2)) atTop (𝓝 0) := by
  let S := fun n : ℕ => {f : Box r → ℝ | Smooth p R f ∧ Vanishes p R i f ∧
    (∫ z in B, (f z - b z)^2) ≤ 1 / ((n : ℝ)+1)}
  have hanti : Antitone S := by
    intro n m h f hf
    exact ⟨hf.1,hf.2.1,hf.2.2.trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ h))⟩
  have h₀ (f) : 0 ≤ coordEnergy p R f :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ (f g) : 0 ≤ fullEnergy p R (f - g) := integral_nonneg fun _ => sq_nonneg _
  have h₂ (n) : ∃ f ∈ S n, coordEnergy p R f ≤ ((r:ℝ)+1) * C := by
    obtain ⟨a,ha⟩ := (ht.eventually (gt_mem_nhds (by positivity :
      (0:ℝ) < 1 / ((n:ℝ)+1)))).exists
    exact ⟨w a,⟨hs a,hz a,le_of_lt ha⟩,(compare_upper (hs a)).trans
      (mul_le_mul_of_nonneg_left (hc a) (by positivity))⟩
  have h₃ (n) (f) (hf : f ∈ S n) (g) (hg : g ∈ S n) :
      ∃ z ∈ S n, fullEnergy p R (f - g) ≤ ((r:ℝ)+1) *
        (2 * coordEnergy p R f + 2 * coordEnergy p R g - 4 * coordEnergy p R z) := by
    refine ⟨mid f g,⟨smooth_mid hf.1 hg.1,vanishes_mid hf.2.1 hg.2.1,
      mid_error hf.1 hg.1 hb hf.2.2 hg.2.2⟩,?_⟩
    rw [← midpoint_identity hf.1 hg.1]
    exact compare_lower (f := f - g) (fun z h => (hf.1 z h).sub (hg.1 z h))
  obtain ⟨v,hv,he⟩ := minimizing_sequence hanti h₀ h₁ (by positivity : (0:ℝ) ≤ (r:ℝ)+1)
    h₂ h₃
  refine ⟨v,fun a => (hv a).1,fun a => (hv a).2.1,?_,he⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hsq : Tendsto (fun a => ∫ z in B, (v a z - b z)^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun a => (hv a).2.2)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := hsq.sqrt
  rw [Real.sqrt_zero] at hlim
  exact hlim.congr' (Eventually.of_forall fun a => by
    rw [← sq_dist (smooth_mem (hv a).1) hb,Real.sqrt_sq dist_nonneg])

/-- Bounded gradient energy and L² approximation suffice to construct
a single approximating sequence in the Dirichlet graph. -/
theorem convex_sequence (hb : MemLp b 2 μB) {w : ℕ → Box r → ℝ}
    (hw : (∀ a, ∀ z ∈ K, ContDiffAt ℝ ∞ (w a) z) ∧
      (∀ a, ∀ z ∈ B, z i ≤ 0 → w a =ᶠ[𝓝 z] 0) ∧
      Tendsto (fun a => ∫ z in B, (w a z - b z)^2) atTop (𝓝 0) ∧
      ∃ C : ℝ, ∀ a, (∫ z in B, ‖fderiv ℝ (w a) z‖^2) ≤ C) :
    ∃ v : ℕ → Box r → ℝ,
      (∀ a, ∀ z ∈ K, ContDiffAt ℝ ∞ (v a) z) ∧
      (∀ a, ∀ z ∈ B, z i ≤ 0 → v a =ᶠ[𝓝 z] 0) ∧
      Tendsto (fun q : ℕ × ℕ => ∫ z in B, (v q.1 z - v q.2 z)^2) atTop (𝓝 0) ∧
      Tendsto (fun q : ℕ × ℕ => ∫ z in B, ‖fderiv ℝ (v q.1 - v q.2) z‖^2)
        atTop (𝓝 0) ∧
      ∀ᵐ z ∂μB, Tendsto (fun a => v a z) atTop (𝓝 (b z)) := by
  obtain ⟨hs,hz,ht,C,hc⟩ := hw
  obtain ⟨v,hv,hzero,hval,hgrad⟩ := convex_approximation (i := i) (w := w) hb hs hz ht hc
  obtain ⟨s,hmono,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hval).exists_seq_tendsto_ae
  have hss : Tendsto (Prod.map s s) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact hmono.tendsto_atTop.prodMap hmono.tendsto_atTop
  refine ⟨fun a => v (s a),fun a => hv (s a),fun a => hzero (s a),?_,
    by simpa only [Function.comp_def,Prod.map_fst,Prod.map_snd,fullEnergy] using hgrad.comp hss,?_⟩
  · have ht' := cauchySeq_iff_tendsto_dist_atTop_0.mp hval.cauchySeq
    have hd := (ht'.comp hss).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at hd
    exact hd.congr' (Eventually.of_forall fun q =>
      sq_dist (smooth_mem (hv (s q.1))) (smooth_mem (hv (s q.2))))
  · filter_upwards [hae,hb.coeFn_toLp,
      ae_all_iff.mpr fun a => (smooth_mem (hv (s a))).coeFn_toLp] with z hz hb' heq
    rw [← hb']
    exact hz.congr' (Eventually.of_forall fun a => heq a)

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
