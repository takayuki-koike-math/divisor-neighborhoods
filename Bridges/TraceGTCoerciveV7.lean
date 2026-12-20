module

public import Bridges.TraceGTTangentialV7

/-!
# Coercivity of the tangential difference test for Lemma 2.3

Expand both finite differences in the first-order weak equation. Take
the principal matrix at the translated point. All other terms can be
estimated using the unshifted gradient, the scalar difference quotient
and uniform first derivative bounds on an intermediate closed ball.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Divergence
open scoped Topology ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 240000

local notation "Box" => ANNS.BoxFormStokes.Model

variable {r : ℕ} {i : Fin (r+1)} {p : Box r} {R : ℝ}
    {A : Fin (r+1) → Fin (r+1) → Box r → ℝ} {g : Box r → ℝ}
    {v : ℕ → Box r → ℝ} {u : Box r → ℝ}
local notation "basis" => Pi.basisFun ℝ (Fin (r+1))

private theorem component_bound (f : Box r → ℝ) (z : Box r) (j : Fin (r+1)) :
    |partialR j f z| ≤ ‖fderiv ℝ f z‖ := by
  simpa only [partialR,Pi.basisFun_apply,Pi.norm_single,norm_one,mul_one,Real.norm_eq_abs]
    using (fderiv ℝ f z).le_opNorm (basis j)

theorem forward_partial {h z : Box r} {f : Box r → ℝ}
    (hf : DifferentiableAt ℝ f z) (hf' : DifferentiableAt ℝ f (z+h)) (j : Fin (r+1)) :
    forward h (partialR j f) z = partialR j (forward h f) z := by
  have hs : HasFDerivAt (fun y => f (y+h)) (fderiv ℝ f (z+h)) z := by
    have he := hf'.hasFDerivAt.comp (f := fun y => y+h) z ((hasFDerivAt_id z).add_const h)
    rw [ContinuousLinearMap.comp_id] at he
    exact he
  let w := ((hs.fun_sub hf.hasFDerivAt).mul_const ‖h‖⁻¹)
  unfold partialR forward
  simp only [div_eq_mul_inv,w.fderiv,smul_apply,smul_eq_mul,sub_apply,mul_comm]

private theorem forward_flux {h z : Box r} {f : Box r → ℝ}
    (hf : DifferentiableAt ℝ f z) (hf' : DifferentiableAt ℝ f (z+h))
    (A : Fin (r+1) → Fin (r+1) → Box r → ℝ) (k : Fin (r+1)) :
    forward h (fun y => ∑ j, A j k y * partialR j f y) z =
      ∑ j, (A j k (z+h) * partialR j (forward h f) z +
        forward h (A j k) z * partialR j f z) := by
  rw [forward,← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [← forward_partial hf hf']
  unfold forward
  ring

theorem weighted_partial {h z : Box r} {f η : Box r → ℝ}
    (hf : DifferentiableAt ℝ f z) (hf' : DifferentiableAt ℝ f (z+h))
    (hη : ContDiff ℝ ∞ η) (k : Fin (r+1)) :
    partialR k (weightedDifference h η f) z =
      η z ^ 2 * partialR k (forward h f) z +
        2 * η z * partialR k η z * forward h f z := by
  have hfwd : DifferentiableAt ℝ (forward h f) z := by
    have hs : DifferentiableAt ℝ (fun y => f (y+h)) z :=
      hf'.comp (f := fun y => y+h) z (differentiableAt_id.add_const h)
    unfold forward
    simp only [div_eq_mul_inv]
    exact ((hs.fun_sub hf).hasFDerivAt.mul_const ‖h‖⁻¹).differentiableAt
  have he := (((hη.differentiable (by simp) z).hasFDerivAt.pow 2).mul hfwd.hasFDerivAt)
  change (fderiv ℝ ((fun y => η y ^ 2) * forward h f) z) (basis k) = _
  rw [he.fderiv]
  simp only [partialR,add_apply,smul_apply,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,
    show 2-1=1 by decide,pow_one]
  ring

private theorem bound_forward {f : Box r → ℝ} {C : ℝ} {z h : Box r}
    (hf : ContDiffOn ℝ ∞ f (Metric.ball p R))
    (hb : ∀ x ∈ Metric.closedBall p (3*R/4), ‖fderiv ℝ f x‖ ≤ C)
    (hs : Metric.closedBall p (3*R/4) ⊆ Metric.ball p R)
    (hz : z ∈ Metric.closedBall p (3*R/4)) (hz' : z+h ∈ Metric.closedBall p (3*R/4))
    (hh : 0 < ‖h‖) : |forward h f z| ≤ C := by
  have hl := (convex_closedBall p (3*R/4)).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hf.contDiffAt (Metric.isOpen_ball.mem_nhds (hs hx))).differentiableAt
      (by simp)) hb hz hz'
  rw [forward,abs_div,abs_of_pos hh,div_le_iff₀ hh]
  simpa only [Real.norm_eq_abs,add_sub_cancel_left] using hl

theorem uniform_bounds (H : HalfBallProblem i p R A g v u)
    {η : Box r → ℝ} (hη : ContDiff ℝ ∞ η) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.closedBall p (3*R/4),
      |η z| ≤ M ∧ ‖fderiv ℝ η z‖ ≤ M ∧
      ∀ j k, |A j k z| ≤ M ∧ ‖fderiv ℝ (A j k) z‖ ≤ M := by
  let K := Metric.closedBall p (3*R/4)
  have hK : K ⊆ Metric.ball p R := Metric.closedBall_subset_ball (by linarith [H.radius])
  let F := fun z => ((η z,fderiv ℝ η z),
      fun j k => (A j k z, fderiv ℝ (A j k) z))
  have hc : ContinuousOn F K := by
    refine (hη.continuous.continuousOn.prodMk
      (hη.continuous_fderiv (by simp)).continuousOn).prodMk
      ?_
    exact continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun k =>
      (((H.coeff j k).continuousOn).mono hK).prodMk
        (((H.coeff j k).continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).mono hK)
  obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  refine ⟨M,(norm_nonneg _).trans (hM p (Metric.mem_closedBall_self (by linarith [H.radius]))),?_⟩
  intro z hz
  have he := (norm_fst_le (F z)).trans (hM z hz)
  have hd := (norm_snd_le (F z)).trans (hM z hz)
  rw [← Real.norm_eq_abs]
  refine ⟨(norm_fst_le _).trans he,(norm_snd_le _).trans he,?_⟩
  intro j k
  have h₂ := (norm_le_pi_norm (F z).2 j).trans hd
  have h₃ := (norm_le_pi_norm ((F z).2 j) k).trans h₂
  rw [← Real.norm_eq_abs]
  exact ⟨(norm_fst_le _).trans h₃,(norm_snd_le _).trans h₃⟩

private theorem term_bound {M X Y a b t e d v x y : ℝ}
    (hm : 0 ≤ M) (hx₀ : 0 ≤ X) (hy₀ : 0 ≤ Y)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (he : |e| ≤ M) (hd : |d| ≤ M)
    (ht : |t| ≤ Y) (hv : |v| ≤ Y) (hx : |e*x| ≤ X) (hy : |e*y| ≤ X) :
    (e*x) * (a * (e*y)) ≤
      (a*x + b*v) * (e^2*y + 2*e*d*t) + (3*M^2*X*Y + 2*M^3*Y^2) := by
  let s := a * (e*x) * (2*d*t)
  let q := b * v * e * (e*y)
  let l := b * v * e * (2*d*t)
  have hs : |s| ≤ M * X * (2 * M * Y) := by
    unfold s
    rw [abs_mul,abs_mul a,abs_mul (2*d),abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
  have hq : |q| ≤ M * Y * M * X := by
    unfold q
    rw [abs_mul,abs_mul,abs_mul]
    gcongr
  have hl : |l| ≤ M * Y * M * (2 * M * Y) := by
    unfold l
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
  have H := add_le_add (add_le_add ((neg_le_abs s).trans hs) ((neg_le_abs q).trans hq))
    ((neg_le_abs l).trans hl)
  unfold s q l at H
  linarith only [H]

theorem young_bound {c K X Y : ℝ} (hc : 0 < c) :
    K*X*Y ≤ c*X^2 + K^2/(4*c)*Y^2 := by
  have h : 0 < 4*c := by positivity
  apply le_of_mul_le_mul_left _ h
  field_simp
  nlinarith only [sq_nonneg (2*c*X-K*Y)]

private theorem excess_bound {T U : ℝ} :
    (1 + |T| + U)^2 ≤ 3 * (1 + T^2 + U^2) := by
  nlinarith only [sq_abs T, sq_nonneg (1 - |T|), sq_nonneg (1 - U), sq_nonneg (|T| - U)]

private theorem quadratic_bound {M : ℝ} (hm : 0 ≤ M)
    {f η : Box r → ℝ} {z h : Box r}
    (hf : DifferentiableAt ℝ f z) (hf' : DifferentiableAt ℝ f (z+h))
    (hη : ContDiff ℝ ∞ η) (he : |η z| ≤ M) (hd : ‖fderiv ℝ η z‖ ≤ M)
    (ha : ∀ j k, |A j k (z+h)| ≤ M) (hb : ∀ j k, |forward h (A j k) z| ≤ M) :
    let X := |η z| * ‖fderiv ℝ (forward h f) z‖
    let Y := 1 + |forward h f z| + ‖fderiv ℝ f z‖
    Poincare.quadratic A (z+h) (η z • fderiv ℝ (forward h f) z) ≤
      (∑ k, forward h (fun y => ∑ j, A j k y * partialR j f y) z *
        partialR k (weightedDifference h η f) z) +
      ((r+1 : ℕ) : ℝ)^2 * (3*M^2*X*Y + 2*M^3*Y^2) := by
  intro X Y
  let L := 3*M^2*X*Y + 2*M^3*Y^2
  have ht : |forward h f z| ≤ Y := by unfold Y; linarith [norm_nonneg (fderiv ℝ f z)]
  have hv (j : Fin (r+1)) : |partialR j f z| ≤ Y :=
    (component_bound _ _ _).trans (by unfold Y; linarith [abs_nonneg (forward h f z)])
  have hx (j : Fin (r+1)) : |η z * partialR j (forward h f) z| ≤ X := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (component_bound _ _ _) (abs_nonneg _)
  have hX : 0 ≤ X := by unfold X; positivity
  have hY : 0 ≤ Y := by unfold Y; positivity
  let w := η z • fderiv ℝ (forward h f) z
  have hsum (k : Fin (r+1)) :
      (∑ j, w (basis j) * (A j k (z+h) * w (basis k))) ≤
        forward h (fun y => ∑ j, A j k y * partialR j f y) z *
          partialR k (weightedDifference h η f) z + ((r+1 : ℕ) : ℝ) * L := by
    rw [forward_flux hf hf',weighted_partial hf hf' hη,Finset.sum_mul]
    rw [show ((r+1 : ℕ) : ℝ) * L = ∑ _j : Fin (r+1), L by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul],← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => term_bound hm hX hY (ha j k) (hb j k) he
      ((component_bound η z k).trans hd) ht (hv j) (hx j) (hx k)
  have htop := Finset.sum_le_sum (s := Finset.univ) fun k _ => hsum k
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,← sq,Finset.sum_comm] at htop
  rw [Poincare.quadratic]
  simp_rw [Finset.mul_sum]
  exact htop

private theorem ellipticity (H : HalfBallProblem i p R A g v u) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ Metric.closedBall p R, ∀ w : Box r →L[ℝ] ℝ,
      2*c*‖w‖^2 ≤ Poincare.quadratic A z w := by
  obtain ⟨B,hB,h⟩ := H.elliptic
  have hb : 0 < B + 1 := by positivity
  refine ⟨(2 * (B + 1))⁻¹,by positivity,fun z hz w => ?_⟩
  have hq : 0 ≤ Poincare.quadratic A z w := by
    simpa only [Poincare.quadratic,Matrix.mulVec,dotProduct,star_trivial,Matrix.of_apply] using
      (H.positive z hz).posSemidef.dotProduct_mulVec_nonneg (fun j => w (basis j))
  have h' : ‖w‖ ^ 2 ≤ (B + 1) * Poincare.quadratic A z w := by
    rw [add_mul,one_mul]
    exact (h z hz w).trans (le_add_of_nonneg_right hq)
  rw [show 2 * (2 * (B+1))⁻¹ = (B+1)⁻¹ by field_simp]
  exact (inv_mul_le_iff₀ hb).mpr h'

private theorem absorb {D M c X T U flux : ℝ} (hD : 0 ≤ D) (hm : 0 ≤ M) (hc : 0 < c)
    (hflux : 2*c*X^2 ≤ flux + D * (3*M^2*X*(1 + |T| + U) + 2*M^3*(1 + |T| + U)^2)) :
    c * X^2 ≤ flux +
      3 * ((D*3*M^2)^2/(4*c) + D*2*M^3) * (1 + T^2 + U^2) := by
  have h := young_bound (K := D*3*M^2) (X := X) (Y := 1 + |T| + U) hc
  have h' := mul_le_mul_of_nonneg_left (excess_bound (T := T) (U := U))
    (show 0 ≤ (D*3*M^2)^2/(4*c) + D*2*M^3 by positivity)
  linarith only [h,h',hflux]

/-- The positive leading term absorbs the cutoff and coefficient errors.
The constants are independent of the step and the approximant. This is
the pointwise estimate on the inner ball used for a tangential step. -/
theorem coercive (H : HalfBallProblem i p R A g v u)
    {η : Box r → ℝ} (hη : ContDiff ℝ ∞ η) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Box r, 0 < ‖h‖ → ‖h‖ < R/4 →
      ∀ a, ∀ z ∈ Metric.ball p (R/2),
      c * η z ^ 2 * ‖fderiv ℝ (forward h (v a)) z‖^2 ≤
        (∑ k, forward h (fun y => ∑ j, A j k y * partialR j (v a) y) z *
          partialR k (weightedDifference h η (v a)) z) +
        C * (1 + (forward h (v a) z)^2 + ‖fderiv ℝ (v a) z‖^2) := by
  obtain ⟨M,hm,hM⟩ := uniform_bounds H hη
  obtain ⟨c,hc,hc'⟩ := ellipticity H
  let D := ((r+1 : ℕ) : ℝ)^2
  have hD : 0 ≤ D := sq_nonneg _
  refine ⟨c,hc,3 * ((D*3*M^2)^2/(4*c) + D*2*M^3),by positivity,?_⟩
  intro h hh hR a z hz
  have hs : Metric.closedBall p (3*R/4) ⊆ Metric.ball p R :=
    Metric.closedBall_subset_ball (by linarith [H.radius])
  have hz₀ : z ∈ Metric.closedBall p (3*R/4) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [H.radius]) hz)
  have hz₁ : z+h ∈ Metric.closedBall p (3*R/4) := by
    rw [Metric.mem_ball] at hz
    rw [Metric.mem_closedBall]
    apply le_trans (dist_triangle _ z p)
    rw [dist_comm (z+h) z,dist_self_add_right]
    linarith
  have hz' := Metric.ball_subset_closedBall (hs hz₀)
  have hz'' := Metric.ball_subset_closedBall (hs hz₁)
  have he := (hM z hz₀).1
  have hd := (hM z hz₀).2.1
  have hA (j k : Fin (r+1)) := ((hM (z+h) hz₁).2.2 j k).1
  have hb (j k : Fin (r+1)) := bound_forward (H.coeff j k)
    (fun y hy => ((hM y hy).2.2 j k).2) hs hz₀ hz₁ hh
  have hq := quadratic_bound hm ((H.smooth a _ hz').differentiableAt (by simp))
    ((H.smooth a _ hz'').differentiableAt (by simp)) hη he hd hA hb
  have hpos := hc' _ hz'' (η z • fderiv ℝ (forward h (v a)) z)
  rw [norm_smul,Real.norm_eq_abs] at hpos
  have H' := absorb hD hm hc (hpos.trans hq)
  rw [mul_pow,sq_abs,← mul_assoc] at H'
  exact H'

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
