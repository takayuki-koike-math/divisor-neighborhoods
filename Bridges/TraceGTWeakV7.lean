module

public import Bridges.TraceGTProblemV7

/-!
# The first weak derivatives in the boundary chart of Lemma 2.3

The value and coordinate derivatives of the Dirichlet approximants
converge in L² on the whole ball, including across the face.
The equation is tested only on the open positive side.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Divergence
open scoped Topology ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

local notation "Box" => ANNS.BoxFormStokes.Model
open _root_.Metric
variable {r : ℕ} {i : Fin (r+1)} {p : Box r} {R : ℝ}
    {A : Fin (r+1) → Fin (r+1) → Box r → ℝ} {g : Box r → ℝ}
    {v : ℕ → Box r → ℝ} {u : Box r → ℝ} (H : HalfBallProblem i p R A g v u)

local notation "B" => Metric.ball p R
local notation "μB" => volume.restrict (Metric.ball p R)

theorem memLp_ball {f : Box r → ℝ} (h : ContinuousOn f (closedBall p R)) :
    MemLp f 2 μB :=
  (memLp_two_iff_integrable_sq ((h.mono ball_subset_closedBall).aestronglyMeasurable
    measurableSet_ball)).mpr (((h.pow 2).integrableOn_compact
      (isCompact_closedBall p R)).mono_set ball_subset_closedBall)

theorem limit_sq {f : ℕ → Box r → ℝ} (hf : ∀ a, MemLp (f a) 2 μB)
    (ht : Tendsto (fun q : ℕ × ℕ => ∫ z in B, (f q.1 z - f q.2 z)^2) atTop (𝓝 0)) :
    ∃ b : Lp ℝ 2 μB, Tendsto (fun a => (hf a).toLp _) atTop (𝓝 b) := by
  apply cauchySeq_tendsto_of_complete
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have he (a b : ℕ) : dist ((hf a).toLp _) ((hf b).toLp _) ^ 2 =
      ∫ z in B, (f a z - f b z)^2 := by
    rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hf a).toLp _) ((hf b).toLp _),
      (hf a).coeFn_toLp,(hf b).coeFn_toLp] with z hz ha hb
    rw [hz,Pi.sub_apply,ha,hb,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have hs := ht.sqrt
  rw [Real.sqrt_zero] at hs
  exact hs.congr' (Eventually.of_forall fun q => by
    rw [← he,Real.sqrt_sq dist_nonneg])

theorem ae_subsequence {f : ℕ → Box r → ℝ} (hf : ∀ a, MemLp (f a) 2 μB)
    {b : Lp ℝ 2 μB} (ht : Tendsto (fun a => (hf a).toLp _) atTop (𝓝 b)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ z ∂μB, Tendsto (fun a => f (s a) z) atTop (𝓝 (b z)) := by
  obtain ⟨s,hs,hae⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  refine ⟨s,hs,?_⟩
  filter_upwards [hae,ae_all_iff.mpr fun a => (hf (s a)).coeFn_toLp] with z hz he
  exact hz.congr' (Eventually.of_forall fun a => he a)

include H

theorem memLp (a : ℕ) : MemLp (v a) 2 μB :=
  memLp_ball fun z hz => (H.smooth a z hz).continuousAt.continuousWithinAt

theorem partial_memLp (j : Fin (r+1)) (a : ℕ) : MemLp (partialR j (v a)) 2 μB :=
  memLp_ball fun z hz => (((H.smooth a z hz).continuousAt_fderiv
    (by simp)).clm_apply continuousAt_const).continuousWithinAt

/-- The L² limit is the prescribed almost everywhere limit. -/
theorem scalar_limit :
    ∃ b : Lp ℝ 2 μB, b =ᵐ[μB] u ∧
      Tendsto (fun a => (H.memLp a).toLp _) atTop (𝓝 b) := by
  obtain ⟨b,hb⟩ := limit_sq H.memLp H.scalar
  obtain ⟨s,hs,hae⟩ := ae_subsequence H.memLp hb
  refine ⟨b,?_,hb⟩
  filter_upwards [hae,H.limit] with z hz h
  exact tendsto_nhds_unique hz (h.comp hs.tendsto_atTop)

theorem zero_ae : ∀ᵐ z ∂μB, z i ≤ 0 → u z = 0 := by
  filter_upwards [ae_restrict_mem measurableSet_ball,H.limit] with z hz h hi
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
    (Eventually.of_forall fun a => (H.zero a z hz hi).self_of_nhds.symm))

private theorem partial_cauchy (j : Fin (r+1)) :
    Tendsto (fun q : ℕ × ℕ => ∫ z in B,
      (partialR j (v q.1) z - partialR j (v q.2) z)^2) atTop (𝓝 0) := by
  let e := Pi.basisFun ℝ (Fin (r+1)) j
  have h := H.energy.mul_const (‖e‖^2)
  rw [zero_mul] at h
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ h
  intro q
  rw [← integral_mul_const]
  have hh (z) (hz : z ∈ closedBall p R) := (H.smooth q.1 z hz).sub (H.smooth q.2 z hz)
  have hd : ContinuousOn (fun z => ‖fderiv ℝ (v q.1 - v q.2) z‖^2 * ‖e‖^2)
      (closedBall p R) := fun z hz => ((((hh z hz).continuousAt_fderiv
        (by simp)).norm.pow 2).mul continuousAt_const).continuousWithinAt
  refine setIntegral_mono_on ((H.partial_memLp j q.1).sub (H.partial_memLp j q.2)).integrable_sq
    ((hd.integrableOn_compact (isCompact_closedBall p R)).mono_set ball_subset_closedBall)
    measurableSet_ball ?_
  intro z hz
  have hl := (fderiv ℝ (v q.1 - v q.2) z).le_opNorm e
  have hl' := pow_le_pow_left₀ (norm_nonneg _) hl 2
  rw [mul_pow,Real.norm_eq_abs,sq_abs] at hl'
  rw [fderiv_sub ((H.smooth q.1 z (ball_subset_closedBall hz)).differentiableAt (by simp))
    ((H.smooth q.2 z (ball_subset_closedBall hz)).differentiableAt (by simp))] at hl' ⊢
  exact hl'

/-- The coordinate derivatives are Cauchy on the entire ball. Their
limits still vanish almost everywhere on the nonpositive side. -/
theorem partial_limit (j : Fin (r+1)) :
    ∃ b : Lp ℝ 2 μB, (∀ᵐ z ∂μB, z i ≤ 0 → b z = 0) ∧
      Tendsto (fun a => (H.partial_memLp j a).toLp _) atTop (𝓝 b) := by
  obtain ⟨b,hb⟩ := limit_sq (H.partial_memLp j) (H.partial_cauchy j)
  obtain ⟨s,_,hae⟩ := ae_subsequence (H.partial_memLp j) hb
  refine ⟨b,?_,hb⟩
  filter_upwards [ae_restrict_mem measurableSet_ball,hae] with z hz h hi
  apply tendsto_nhds_unique h
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun a => ?_)
  change (0 : ℝ) = partialR j (v (s a)) z
  rw [partialR,(H.zero (s a) z hz hi).fderiv_eq]
  simp

omit H in
theorem pairing_limit {f : ℕ → Box r → ℝ} (hf : ∀ a, MemLp (f a) 2 μB)
    {b : Lp ℝ 2 μB} (ht : Tendsto (fun a => (hf a).toLp _) atTop (𝓝 b))
    {b' : Box r → ℝ} (hb : b =ᵐ[μB] b') {ψ : Box r → ℝ} (hψ : MemLp ψ 2 μB) :
    Tendsto (fun a => ∫ z in B, f a z * ψ z) atTop (𝓝 (∫ z in B, b' z * ψ z)) := by
  have he {d : Lp ℝ 2 μB} {w : Box r → ℝ} (hw : d =ᵐ[μB] w) :
      ⟪d,hψ.toLp _⟫_ℝ = ∫ z in B, w z * ψ z := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw,hψ.coeFn_toLp] with z hz he
    rw [Real.inner_apply,hz,he,mul_comm]
  have h := ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hψ.toLp _))
  rw [he hb] at h
  exact h.congr' (Eventually.of_forall fun a => he (hf a).coeFn_toLp)

omit H in
theorem op_support (A : Fin (r+1) → Fin (r+1) → Box r → ℝ) (φ : Box r → ℝ) :
    tsupport (realOp A φ) ⊆ tsupport φ := by
  intro z hz
  by_contra hz'
  have he : EqOn φ 0 (tsupport φ)ᶜ := fun _ hy => image_eq_zero_of_notMem_tsupport hy
  have he' := (realOp_congr A (isClosed_tsupport φ).isOpen_compl he).eventuallyEq_of_mem
    ((isClosed_tsupport φ).isOpen_compl.mem_nhds hz')
  have h0 : realOp A 0 = 0 := by
    funext y
    simp [realOp,partialR]
  rw [h0] at he'
  exact notMem_tsupport_iff_eventuallyEq.mpr he' hz

omit H in
theorem op_memLp (ha : ∀ j k, ContDiffOn ℝ ∞ (A j k) B)
    {φ : Box r → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ B) :
    MemLp (realOp A φ) 2 μB := by
  have h : ContDiffOn ℝ ∞ (realOp A φ) B := by
    apply ContDiffOn.sum
    intro j _
    have hj : ContDiffOn ℝ ∞ (fun z => ∑ k, A j k z * partialR k φ z) B :=
      ContDiffOn.sum fun k _ => (ha j k).mul
        (((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).contDiffOn)
    exact (hj.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).clm_apply contDiffOn_const
  apply memLp_ball
  intro z _
  by_cases hz : z ∈ B
  · exact (h.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).continuousWithinAt
  have he' : realOp A φ =ᶠ[𝓝 z] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h => hz (hs (op_support A φ h))
  exact (continuousAt_const.congr_of_eventuallyEq he').continuousWithinAt

/-- The limit solves the prescribed equation on the positive side. -/
theorem dual_limit (φ : Box r → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ B ∩ {z | 0 < z i}) (hc : HasCompactSupport φ) :
    (∫ z in B, u z * realOp A φ z) = ∫ z in B, g z * φ z := by
  obtain ⟨_,he,ht⟩ := H.scalar_limit
  exact tendsto_nhds_unique
    (pairing_limit H.memLp ht he (op_memLp H.coeff hφ (hs.trans inter_subset_left)))
    (H.dual φ hφ hs hc)

private theorem test_derivative (j : Fin (r+1)) (a : ℕ)
    {φ : Box r → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ B) :
    (∫ z in B, v a z * partialR j φ z) = -(∫ z in B, partialR j (v a) z * φ z) := by
  have hφ' : MemLp φ 2 μB := memLp_ball hφ.continuous.continuousOn
  have hd : MemLp (partialR j φ) 2 μB := memLp_ball
    ((hφ.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const).continuousOn
  have hv (z) (hz : z ∉ B) : φ z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (hs h))
  have hdv (z) (hz : z ∉ B) : partialR j φ z = 0 := by
    have h := image_eq_zero_of_notMem_tsupport
      (f := fderiv ℝ φ) (x := z) (fun h => hz (hs (tsupport_fderiv_subset ℝ h)))
    rw [partialR,h]
    rfl
  have hl (z) (hz : z ∉ B) : v a z * partialR j φ z = 0 := by rw [hdv z hz,mul_zero]
  have hr (z) (hz : z ∉ B) : partialR j (v a) z * φ z = 0 := by rw [hv z hz,mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hl,
    setIntegral_eq_integral_of_forall_compl_eq_zero hr]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (IntegrableOn.integrable_of_forall_notMem_eq_zero ((H.partial_memLp j a).integrable_mul hφ') hr)
    (IntegrableOn.integrable_of_forall_notMem_eq_zero ((H.memLp a).integrable_mul hd) hl)
    (IntegrableOn.integrable_of_forall_notMem_eq_zero ((H.memLp a).integrable_mul hφ')
      (fun z hz => by rw [hv z hz,mul_zero]))
    (fun z hz => (H.smooth a z (ball_subset_closedBall (hs hz))).differentiableAt (by simp))
    (fun z _ => hφ.differentiable (by simp) z)

/-- The limits are the weak derivatives across the face. Here tests
may meet both sides of the ball, since the approximants vanish near
the face and are smooth on the full ball. -/
theorem weak_partial (j : Fin (r+1)) :
    ∃ b : Lp ℝ 2 μB, (∀ᵐ z ∂μB, z i ≤ 0 → b z = 0) ∧
      Tendsto (fun a => (H.partial_memLp j a).toLp _) atTop (𝓝 b) ∧
      ∀ φ : Box r → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ B →
        (∫ z in B, u z * partialR j φ z) = -(∫ z in B, b z * φ z) := by
  obtain ⟨_,he,ht⟩ := H.scalar_limit
  obtain ⟨b,hz,hb⟩ := H.partial_limit j
  refine ⟨b,hz,hb,fun φ hφ hs => ?_⟩
  have hφ' : MemLp φ 2 μB := memLp_ball hφ.continuous.continuousOn
  have hd : MemLp (partialR j φ) 2 μB := memLp_ball
    ((hφ.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const).continuousOn
  have hr := (pairing_limit (H.partial_memLp j) hb EventuallyEq.rfl hφ').neg
  exact tendsto_nhds_unique (pairing_limit H.memLp ht he hd)
    (hr.congr' (Eventually.of_forall fun a => (H.test_derivative j a hφ hs).symm))

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
