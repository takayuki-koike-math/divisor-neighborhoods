module

public import Bridges.TraceGTNormalV7
public import Bridges.TraceGTWeakV7

/-!
# Recovering the pure normal second derivative for Lemma 2.3

Once the tangential estimates hold across the face, use symmetry on
smooth tests and the equation on the positive side. This gives a single
L² bound on all distributional second derivatives there.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Divergence
open scoped Topology ContDiff Classical InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 240000

local notation "Box" => ANNS.BoxFormStokes.Model
open _root_.Metric
variable {r : ℕ} {i : Fin (r+1)} {p : Box r} {R : ℝ}
    {A : Fin (r+1) → Fin (r+1) → Box r → ℝ} {g : Box r → ℝ}
    {v : ℕ → Box r → ℝ} {u : Box r → ℝ}
local notation "B" => Metric.ball p R
local notation "μB" => volume.restrict (Metric.ball p R)
local notation "S" => Metric.ball p (R/4)

private def size (p : Box r) (R : ℝ) (f : Box r → ℝ) : ℝ :=
  Real.sqrt (∫ z in Metric.ball p R, f z ^ 2)

private theorem mem_ball₂ {f : Box r → ℝ} (hf : ContDiff ℝ ∞ f) : MemLp f 2 μB :=
  (memLp_two_iff_integrable_sq (hf.continuous.aestronglyMeasurable)).mpr
    (((hf.continuous.continuousOn.pow 2).integrableOn_compact
      (isCompact_closedBall p R)).mono_set ball_subset_closedBall)

private theorem pair_bound {f : Box r → ℝ} (hf : MemLp f 2 μB)
    {ψ : Box r → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    |∫ z in B, f z * ψ z| ≤ ‖hf.toLp f‖ * size p R ψ := by
  have ht : MemLp ψ 2 μB := mem_ball₂ hψ
  have he : ⟪hf.toLp f,ht.toLp ψ⟫_ℝ = ∫ z in B, f z * ψ z := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,ht.coeFn_toLp] with z hz ht'
    rw [Real.inner_apply,hz,ht']
  have hv : ‖ht.toLp ψ‖ ^ 2 = ∫ z in B, ψ z ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht.coeFn_toLp] with z hz
    rw [Real.inner_apply,hz,sq]
  rw [← he,size,← hv,Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm _ _

theorem mixed_eq (j k : Fin (r+1)) {φ : Box r → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    partialR j (partialR k φ) = partialR k (partialR j φ) := by
  funext x
  have hd := (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  let e := Pi.basisFun ℝ (Fin (r+1))
  have hd' (l : Fin (r+1)) :
      fderiv ℝ (partialR l φ) x = (fderiv ℝ (fderiv ℝ φ) x).flip (e l) := by
    unfold partialR
    rw [fderiv_clm_apply hd (differentiableAt_const (e l))]
    simp
  change fderiv ℝ (partialR k φ) x (e j) = fderiv ℝ (partialR j φ) x (e k)
  rw [hd' k,hd' j]
  exact ((hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq _ _

private theorem multiply_bound (hr : 0 < R) (L : (Box r → ℝ) → ℝ)
    {C : ℝ} (hL : ∀ ψ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ S → HasCompactSupport ψ →
      |L ψ| ≤ C * size p R ψ)
    {a : Box r → ℝ} (ha : ContDiffOn ℝ ∞ a B) :
    ∃ M : ℝ, ∀ ψ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ S → HasCompactSupport ψ →
      |L (a * ψ)| ≤ M * size p R ψ := by
  have hS : closedBall p (R/4) ⊆ B := closedBall_subset_ball (by linarith)
  obtain ⟨M,hM⟩ := (isCompact_closedBall p (R/4)).exists_bound_of_continuousOn
    (ha.continuousOn.mono hS)
  have hm := (norm_nonneg _).trans (hM p (mem_closedBall_self (by positivity)))
  refine ⟨|C| * M,fun ψ hψ hs hc => ?_⟩
  have hsub : tsupport (a * ψ) ⊆ S := tsupport_mul_subset_right.trans hs
  have hmul : ContDiff ℝ ∞ (a * ψ) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases h : z ∈ B
    · exact (ha.contDiffAt (isOpen_ball.mem_nhds h)).mul hψ.contDiffAt
    have hz : z ∉ tsupport (a * ψ) := fun hh => h (hS (ball_subset_closedBall (hsub hh)))
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)
  have ht : size p R (a * ψ) ≤ M * size p R ψ := by
    unfold size
    rw [← Real.sqrt_sq hm,← Real.sqrt_mul (sq_nonneg M),← integral_const_mul]
    apply Real.sqrt_le_sqrt
    refine setIntegral_mono_on (mem_ball₂ hmul).integrable_sq
      ((mem_ball₂ hψ).integrable_sq.const_mul _) measurableSet_ball ?_
    intro z _
    rw [Pi.mul_apply,mul_pow]
    by_cases hz : z ∈ S
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [← sq_abs (a z)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM z (ball_subset_closedBall hz)) 2
    · rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport ψ from fun h => hz (hs h))]
      simp
  rw [mul_assoc]
  exact (hL _ hmul hsub hc.mul_left).trans (mul_le_mul (le_abs_self C) ht
    (Real.sqrt_nonneg _) (abs_nonneg _))


private theorem first_bound (H : HalfBallProblem i p R A g v u) (j : Fin (r+1)) :
    ∃ C : ℝ, ∀ φ : Box r → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ S → HasCompactSupport φ →
      |∫ z in B, u z * partialR j φ z| ≤ C * size p R φ := by
  obtain ⟨b,_,_,hb⟩ := H.weak_partial j
  refine ⟨‖(Lp.memLp b).toLp _‖,fun φ hf hs _ => ?_⟩
  rw [hb φ hf (hs.trans (ball_subset_ball (by linarith [H.radius]))),abs_neg]
  exact pair_bound (Lp.memLp b) hf

private theorem d_contDiff {φ : Box r → ℝ} (hφ : ContDiff ℝ ∞ φ) (k : Fin (r+1)) :
    ContDiff ℝ ∞ (partialR k φ) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem normal_formula (H : HalfBallProblem i p R A g v u)
    {ψ : Box r → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ S ∩ {z | 0 < z i})
    (hc : HasCompactSupport ψ) :
    let φ := (A i i)⁻¹ * ψ
    (∫ z in B, u z * partialR i (partialR i ψ) z) =
      (∫ z in B, g z * φ z) +
      (∑ j, ∑ k, ∫ z in B, u z * partialR j (partialR k (A j k) * φ) z) -
      ∑ j, ∑ k, if j = i ∧ k = i then 0 else
        ∫ z in B, u z * partialR j (partialR k (A j k * φ)) z := by
  obtain ⟨_,he,hl⟩ := H.scalar_limit
  let W := S ∩ {z | 0 < z i}
  have hW : W ⊆ B := inter_subset_left.trans (ball_subset_ball (by linarith [H.radius]))
  have hw : IsOpen W := isOpen_ball.inter (isOpen_lt continuous_const (continuous_apply i))
  have hW' : W ⊆ B ∩ {z | 0 < z i} := subset_inter hW inter_subset_right
  let d₁ := fun j (φ : Box r → ℝ) => -(∫ z in B, u z * partialR j φ z)
  let d₂ := fun j k (φ : Box r → ℝ) => ∫ z in B, u z * partialR j (partialR k φ) z
  have h := normal_pair_limit i isOpen_ball hW hw H.coeff
    (fun z hz => H.positive z (ball_subset_closedBall (hW hz))) v
    (fun a z hz => (H.smooth a z (ball_subset_closedBall hz)).continuousAt.continuousWithinAt)
    g (fun φ hf ht hφ => H.dual φ hf (ht.trans hW') hφ)
    d₁ d₂ (fun j φ hf _ _ => by
      rw [show -d₁ j φ = ∫ z in B, u z * partialR j φ z from neg_neg _]
      exact pairing_limit H.memLp hl he (mem_ball₂ (d_contDiff hf j)))
    (fun j k _ φ hf _ _ => pairing_limit H.memLp hl he
      (mem_ball₂ (d_contDiff (d_contDiff hf k) j))) hψ hs hc
  have hf := pairing_limit H.memLp hl he (mem_ball₂ (d_contDiff (d_contDiff hψ i) i))
  simpa only [d₁,d₂,Finset.sum_neg_distrib,sub_neg_eq_add] using tendsto_nhds_unique hf h

private theorem sum_bound {f C : Fin (r+1) → Fin (r+1) → ℝ} {D : ℝ}
    (h : ∀ j k, |f j k| ≤ C j k * D) :
    |∑ j, ∑ k, f j k| ≤ (∑ j, ∑ k, C j k) * D := by
  simp only [Finset.sum_mul]
  exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => h j k))

/-- If the mixed estimates hold for tests across the face, the equation
bounds every second derivative on the positive side. The estimate is
uniform even for tests whose supports approach the face. -/
theorem hessian_bound (H : HalfBallProblem i p R A g v u)
    (hm : ∃ C : ℝ, ∀ j : Fin (r+1), j ≠ i → ∀ k, ∀ φ : Box r → ℝ,
      ContDiff ℝ ∞ φ → tsupport φ ⊆ S → HasCompactSupport φ →
      |∫ z in B, u z * partialR j (partialR k φ) z| ≤
        C * Real.sqrt (∫ z in B, (φ z)^2)) :
    ∃ C : ℝ, ∀ j k, ∀ φ : Box r → ℝ, ContDiff ℝ ∞ φ →
      tsupport φ ⊆ S ∩ {z | 0 < z i} → HasCompactSupport φ →
      |∫ z in B, u z * partialR j (partialR k φ) z| ≤
        C * Real.sqrt (∫ z in B, (φ z)^2) := by
  obtain ⟨C,hC⟩ := hm
  let b := (A i i)⁻¹
  have hb : ContDiffOn ℝ ∞ b B := (H.coeff i i).inv fun z hz =>
    (H.positive z (ball_subset_closedBall hz)).diag_pos.ne'
  let d₁ := fun j (φ : Box r → ℝ) => ∫ z in B, u z * partialR j φ z
  let d₂ := fun j k (φ : Box r → ℝ) =>
    if j = i ∧ k = i then 0 else ∫ z in B, u z * partialR j (partialR k φ) z
  have hmix (j k : Fin (r+1)) (hj : ¬(j = i ∧ k = i)) (φ : Box r → ℝ)
      (hf : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ S) (hc : HasCompactSupport φ) :
      |∫ z in B, u z * partialR j (partialR k φ) z| ≤ C * size p R φ := by
    by_cases h : j = i
    · rw [mixed_eq j k hf]
      exact hC k (fun h' => hj ⟨h,h'⟩) j φ hf hs hc
    exact hC j h k φ hf hs hc
  have hm₂ (j k) (φ : Box r → ℝ) (hf : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ S)
      (hc : HasCompactSupport φ) : |d₂ j k φ| ≤ |C| * size p R φ := by
    unfold d₂
    split
    · rw [abs_zero]
      exact mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    · next h =>
      exact (hmix j k h φ hf hs hc).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
  choose M₁ h₁ using fun (j k : Fin (r+1)) =>
    multiply_bound H.radius (d₁ j) (first_bound H j).choose_spec
      (a := partialR k (A j k) * b)
      ((((H.coeff j k).fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).clm_apply
        contDiffOn_const).mul hb)
  choose M₂ h₂ using fun (j k : Fin (r+1)) =>
    multiply_bound H.radius (d₂ j k) (hm₂ j k) (a := A j k * b) ((H.coeff j k).mul hb)
  obtain ⟨M,hM⟩ := multiply_bound H.radius (fun φ => ∫ z in B, g z * φ z)
    (C := ‖H.load.toLp _‖) (fun ψ hf _ _ => pair_bound H.load hf) hb
  let D := M + (∑ j, ∑ k, M₁ j k) + ∑ j, ∑ k, M₂ j k
  refine ⟨max C D,fun j k ψ hf hs hc => ?_⟩
  have hS := hs.trans inter_subset_left
  by_cases h : j = i ∧ k = i
  · obtain ⟨rfl,rfl⟩ := h
    let φ := b * ψ
    have hh₀ : |∫ z in B, g z * φ z| ≤ M * size p R ψ := by
      exact hM ψ hf hS hc
    have hh₁ : |∑ j, ∑ k, d₁ j (partialR k (A j k) * φ)| ≤
        (∑ j, ∑ k, M₁ j k) * size p R ψ := by
      apply sum_bound
      intro j k
      have ht := h₁ j k ψ hf hS hc
      rw [mul_assoc] at ht
      exact ht
    have hh₂ : |∑ j, ∑ k, d₂ j k (A j k * φ)| ≤ (∑ j, ∑ k, M₂ j k) * size p R ψ := by
      apply sum_bound
      intro j k
      have ht := h₂ j k ψ hf hS hc
      rw [mul_assoc] at ht
      exact ht
    rw [normal_formula H hf hs hc]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hh₀ hh₁))
      hh₂).trans ?_)
    rw [← add_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right C D) (Real.sqrt_nonneg _)
  exact (hmix j k h ψ hf hS hc).trans
    (mul_le_mul_of_nonneg_right (le_max_left C D) (Real.sqrt_nonneg _))

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
