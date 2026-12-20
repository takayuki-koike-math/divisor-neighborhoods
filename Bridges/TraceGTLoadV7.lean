module

public import Bridges.TraceGTShiftV7
public import Bridges.TraceGTCoerciveV7

/-!
# The L² load in the tangential test

To differentiate the equation later, the right hand side must allow
terms containing second weak derivatives. Shift the *test* and absorb
the resulting first derivative against the principal term.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Kahler
open ANNS.ChapterIII ComplexTangent ANNS.OrientedAtlasIntegral
open scoped Topology Manifold ContDiff NNReal ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

local notation "Box" => ANNS.BoxFormStokes.Model

open Divergence _root_.Metric
open scoped InnerProductSpace
variable {r : ℕ} {i : Fin (r+1)} {p : Box r} {R : ℝ}
    {A : Fin (r+1) → Fin (r+1) → Box r → ℝ} {g : Box r → ℝ}
    {v : ℕ → Box r → ℝ} {u : Box r → ℝ} (H : HalfBallProblem i p R A g v u)


local notation "B" => Metric.ball p R
local notation "M" => Metric.ball p (R/2)

private theorem backward_estimate {w : Box r → ℝ} (hw : ContDiff ℝ ∞ w)
    (hs : tsupport w ⊆ M) {h : Box r} (hh : ‖h‖ < R/4) :
    (∫ z in B, (-backward h w z)^2) ≤ ∫ z in M, ‖fderiv ℝ w z‖^2 := by
  have hR : 0 < R := by linarith [norm_nonneg h]
  have he : (fun z => -backward h w z) = forward (-h) w := by
    ext z
    simp only [backward,forward,norm_neg,← sub_eq_add_neg,← neg_div,neg_sub]
  have hzero (z) (hz : z ∉ M) : ‖fderiv ℝ w z‖^2 = 0 := by
    have e : w =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hz (hs h)
    rw [e.fderiv_eq]
    simp
  have hi := forward_integral_le (p := p) (R := 2*R) (h := -h)
    (fun _ _ => hw.contDiffAt) (by rw [norm_neg]; linarith)
  rw [show 2*R/2 = R by ring,setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Metric.ball p (2*R)) (fun z hz => hzero z (fun h =>
      hz (ball_subset_ball (by linarith : R/2 ≤ 2*R) h)))] at hi
  simp_rw [show ∀ z, -backward h w z = forward (-h) w z from congrFun he]
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]

private theorem weighted_gradient {η f : Box r → ℝ} {z : Box r} {L : ℝ}
    (hη : ContDiff ℝ ∞ η) (hf : DifferentiableAt ℝ f z)
    (h₁ : |η z| ≤ L) (h₂ : ‖fderiv ℝ η z‖ ≤ L) :
    ‖fderiv ℝ (fun y => η y ^ 2 * f y) z‖ ^ 2 ≤
      2 * L^2 * (η z ^ 2 * ‖fderiv ℝ f z‖^2) + 8 * L^4 * f z ^ 2 := by
  have e := (((hη.differentiable (by simp) z).hasFDerivAt.pow 2).mul hf.hasFDerivAt)
  change ‖fderiv ℝ ((fun y => η y ^ 2) * f) z‖ ^ 2 ≤ _
  rw [e.fderiv]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2)
  simp only [norm_smul,Real.norm_eq_abs,abs_pow,abs_mul,nsmul_eq_mul,abs_of_pos (by norm_num : (0:ℝ)<2),Nat.cast_ofNat,
    Nat.reduceSub,pow_one]
  have hL := (abs_nonneg _).trans h₁
  have hx := sq_nonneg (L * |η z| * ‖fderiv ℝ f z‖ - 2 * L^2 * |f z|)
  have ht : (|η z| ^ 2 * ‖fderiv ℝ f z‖ + |f z| * (2 * |η z| * ‖fderiv ℝ η z‖)) ≤
      L * |η z| * ‖fderiv ℝ f z‖ + 2 * L^2 * |f z| := by
    rw [sq,sq]
    refine add_le_add (by gcongr) ?_
    rw [mul_comm |f z|,← mul_assoc]
    gcongr
  apply le_trans (pow_le_pow_left₀ (by positivity) ht 2)
  rw [← sq_abs (η z),← sq_abs (f z)]
  linarith only [hx]

private theorem negative_pair {φ : Box r → ℝ} (hg : MemLp g 2 (volume.restrict B))
    (hφ : ContDiff ℝ ∞ φ) {δ : ℝ} (hd : 0 < δ) :
    -(∫ z in B, g z * φ z) ≤ δ * (∫ z in B, (φ z)^2) +
      1/(4*δ) * (∫ z in B, (g z)^2) := by
  have h : MemLp φ 2 (volume.restrict B) :=
    (memLp_two_iff_integrable_sq (hφ.continuous.aestronglyMeasurable)).mpr
      (((hφ.continuous.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall p R)).mono_set ball_subset_closedBall)
  have he := h.integrable_sq.const_mul δ
  have hg' := hg.integrable_sq.const_mul (1/(4*δ))
  rw [← integral_neg,← integral_const_mul,← integral_const_mul,← integral_add he hg']
  apply integral_mono (hg.integrable_mul h).neg (he.add hg')
  intro z
  change -(g z * φ z) ≤ δ * (φ z)^2 + 1/(4*δ) * (g z)^2
  have he' := young_bound (K := 1) (X := -(φ z)) (Y := g z) hd
  rw [one_pow,neg_sq] at he'
  linarith only [he']

variable {η : Box r → ℝ} {h : Box r}

include H in
theorem load_bound (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ M)
    {c : ℝ} (hc : 0 < c) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ K : ℝ, ∀ h : Box r, h i = 0 → ‖h‖ < R/4 → ∀ a,
    IntegrableOn (fun z => η z ^ 2 * ‖fderiv ℝ (forward h (v a)) z‖ ^ 2) M volume →
    IntegrableOn (fun z => (forward h (v a) z)^2) M volume →
    -(∫ z in B, g z * tangentialTest h η (v a) z) ≤
      c * (∫ z in M, η z ^ 2 * ‖fderiv ℝ (forward h (v a)) z‖^2) +
      L * (∫ z in M, (forward h (v a) z)^2) + K := by
  obtain ⟨U,hU,hb⟩ := H.uniform_bounds hη
  let δ := c / (2*U^2 + 1)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ * (8 * U^4),by positivity,1/(4*δ) * (∫ z in B, (g z)^2),?_⟩
  intro h ht hh a he hf
  let w := weightedDifference h η (v a)
  have hw : ContDiff ℝ ∞ w := H.weighted_smooth hh hη hs a
  have hws : tsupport w ⊆ M := (H.weighted_support ht hh hs a).trans inter_subset_left
  have hi : IntegrableOn (fun z => ‖fderiv ℝ w z‖ ^ 2) M volume :=
    ((((hw.continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall p (R/2))).mono_set ball_subset_closedBall)
  have hw' := setIntegral_mono_on hi ((he.const_mul (2 * U^2)).add
      (hf.const_mul (8 * U^4))) measurableSet_ball (fun z hz => by
    have h₀ : z ∈ closedBall p (3*R/4) := ball_subset_closedBall
      (ball_subset_ball (by linarith [H.radius]) hz)
    have h₁ : z ∈ closedBall p R := closedBall_subset_closedBall (by linarith [H.radius]) h₀
    have h₂ : z+h ∈ closedBall p R := by
      rw [mem_closedBall]
      apply le_trans (dist_triangle _ z p)
      rw [dist_comm (z+h) z,dist_self_add_right]
      rw [mem_ball] at hz
      linarith [H.radius]
    have hd' : DifferentiableAt ℝ (fun y => v a (y+h)) z :=
      ((H.smooth a _ h₂).differentiableAt (by simp)).comp z (differentiableAt_id.add_const h)
    have hq : DifferentiableAt ℝ (forward h (v a)) z := by
      unfold forward
      simp only [div_eq_mul_inv]
      exact ((hd'.fun_sub ((H.smooth a _ h₁).differentiableAt (by simp))).hasFDerivAt.mul_const
        ‖h‖⁻¹).differentiableAt
    exact weighted_gradient hη hq (hb z h₀).1 (hb z h₀).2.1)
  simp only [Pi.add_apply] at hw'
  rw [integral_add (he.const_mul _) (hf.const_mul _),integral_const_mul,integral_const_mul] at hw'
  have hb' := (backward_estimate hw hws hh).trans hw'
  refine (negative_pair H.load (H.tangential_admissible ht hh hη hs a).1 hd).trans
    (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left hb' hd.le).trans ?_
  rw [mul_add,← mul_assoc δ (2 * U^2),← mul_assoc δ (8 * U^4)]
  have hd' : δ * (2 * U^2) ≤ c := by
    apply le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le)
    exact le_of_eq (div_mul_cancel₀ c (by positivity : 2 * U^2 + 1 ≠ 0))
  exact add_le_add (mul_le_mul_of_nonneg_right hd' (integral_nonneg fun _ => by positivity)) le_rfl

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
