module

public import Bridges.TraceGTCoerciveV7
public import Bridges.TraceGTFluxV7
public import Bridges.TraceGTTransferV7

/-!
# Passing to the diagonal in the tangential test

With the displacement fixed, both the translated fluxes and the first
derivatives of the weighted differences converge strongly in L² on
the smaller ball. This justifies using a common index in the estimate.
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


variable {h : Box r} {η : Box r → ℝ}
local notation "B" => Metric.ball p R
local notation "M" => Metric.ball p (R/2)
local notation "μM" => volume.restrict (Metric.ball p (R/2))

private theorem diagonal {P : ℕ → ℕ → ℝ} {G : ℕ → ℝ} {L : ℝ}
    (hp : Tendsto (fun q : ℕ × ℕ => P q.1 q.2) atTop (𝓝 L))
    (hg : ∀ a, Tendsto (fun b => P b a) atTop (𝓝 (-(G a)))) :
    Tendsto (fun a => P a a + G a) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have he := div_pos hε (by norm_num : (0:ℝ) < 3)
  obtain ⟨q,hq⟩ := Metric.tendsto_atTop.mp hp _ he
  refine ⟨max q.1 q.2,fun a ha => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ha
  obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp (hg a) _ he
  let b := max n q.1
  have ha' : dist (P a a) L < ε/3 := hq (a,a) ⟨h₁,h₂⟩
  have hb' : dist (P b a) L < ε/3 := hq (b,a) ⟨le_max_right _ _,h₂⟩
  have hc : dist (P b a) (-G a) < ε/3 := hn b (le_max_left _ _)
  rw [dist_zero_right,← sub_neg_eq_add,← dist_eq_norm]
  linarith [dist_triangle (P a a) L (P b a),dist_triangle (P a a) (P b a) (-G a),
    dist_comm L (P b a)]

include H in
theorem weighted_strong (hh : ‖h‖ < R/4) (hη : ContDiff ℝ ∞ η) (k : Fin (r+1)) :
    StrongLimit μM (fun a => partialR k (weightedDifference h η (v a))) := by
  have hd : Continuous (partialR k η) :=
    ((hη.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hc : Continuous (fun z => 2 * η z * partialR k η z) :=
    (continuous_const.mul hη.continuous).mul hd
  have ha := ((H.partial_strong k).on_forward hh).mul (hη.continuous.pow 2).continuousOn
  have hb := (H.scalar_strong.on_forward hh).mul hc.continuousOn
  refine (ha.add hb).congr fun a => ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  have h₁ := (H.smooth a _ (ball_subset_closedBall
    (ball_subset_ball (by linarith [H.radius] : R/2 ≤ R) hz))).differentiableAt (by simp)
  have h₂ := (H.smooth a _ (ball_subset_closedBall
    (translated_inside hh (ball_subset_closedBall hz)))).differentiableAt (by simp)
  rw [weighted_partial h₁ h₂ hη,forward_partial h₁ h₂,Pi.pow_apply]

private theorem localized {f : Box r → ℝ} (hs : ∀ z ∉ M, f z = 0) (hr : 0 < R) :
    (∫ z in M, f z) = ∫ z in B, f z := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
    hs z (fun h => hz (ball_subset_ball (by linarith : R/2 ≤ R) h)))).symm

include H in
theorem tangential_diagonal (ht : h i = 0) (hh : ‖h‖ < R/4)
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ M) :
    Tendsto (fun a => (∫ z in M, ∑ k,
      forward h (fun y => ∑ j, A j k y * partialR j (v a) y) z *
        partialR k (weightedDifference h η (v a)) z) +
      (∫ z in B, g z * tangentialTest h η (v a) z)) atTop (𝓝 0) := by
  let F := fun k a => forward h (fun y => ∑ j, A j k y * partialR j (v a) y)
  let W := fun a => weightedDifference h η (v a)
  let P := fun b a => ∫ z in M, ∑ k, F k b z * partialR k (W a) z
  let G := fun a => ∫ z in B, g z * tangentialTest h η (v a) z
  choose L hL using fun k => (H.flux_strong hh k).pair (H.weighted_strong hh hη k)
  apply diagonal (P := P) (G := G) (L := ∑ k, L k)
  · apply (tendsto_finsetSum Finset.univ fun k _ => hL k).congr'
    exact Eventually.of_forall fun q => (integral_finsetSum _
      (fun k _ => (H.flux_strong hh k).integrable (H.weighted_strong hh hη k) q.1 q.2)).symm
  intro a
  have hW : tsupport (W a) ⊆ M := (H.weighted_support ht hh hs a).trans inter_subset_left
  refine (H.tangential_transfer ht hh hη hs a).congr' (Eventually.of_forall fun b => ?_)
  symm
  apply localized _ H.radius
  intro z hz
  have he : W a =ᶠ[𝓝 z] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun hy => hz (hW hy))
  exact Finset.sum_eq_zero fun k _ => by rw [partialR,he.fderiv_eq]; simp

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
