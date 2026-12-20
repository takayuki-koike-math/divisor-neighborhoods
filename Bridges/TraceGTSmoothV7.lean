module
public import Bridges.TraceGTHigherV7
public import Bridges.TraceGTWeightsV7
public import Bridges.TraceGTExtensionV7
public import Bridges.TraceGTReflectionPairV7
public import Bridges.TraceGTLocalizeV7
public import Bridges.TraceGTDistributionV7

/-!
# Smoothness across the face in Lemma 2.3

Localize the estimates on the positive side and use one system of
reflection coefficients for the function and its whole weak jet.
The cancellation for normal derivatives makes the resulting family
closed under weak differentiation on the entire coordinate space.
ANNS I.8 then supplies a smooth representative.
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


theorem smooth_extension {f : Box r → ℝ} (hc : HasCompactSupport f)
    (hr : ∀ x m, Regular i x m f) :
    ∃ F : Box r → ℝ, ContDiff ℝ ∞ F ∧ ∀ᵐ z ∂volume, 0 < z i → f z = F z := by
  obtain ⟨b,a,hb,ha⟩ := reflection_weights
  let P := fun G : Box r → ℝ => MemLp G 2 volume ∧ HasCompactSupport G ∧
    ∃ (m : ℕ) (h : Box r → ℝ), HasCompactSupport h ∧ (∀ x k, Regular i x k h) ∧
      Extends i b a m h G
  have hd (G : Box r → ℝ) (hG : P G) (j : Fin (r+1)) :
      ∃ D, P D ∧ ∀ φ : Box r → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ z, G z * partialR j φ z) = -(∫ z, D z * φ z) := by
    obtain ⟨_,_,m,h,hs,hh,he⟩ := hG
    obtain ⟨d,hd,hr',hweak⟩ := localize_derivative hs hh j
    have hl := localized_memLp hd hr'
    let t := if j = i then m+1 else m
    obtain ⟨D,hD,hK,_,hpair⟩ := reflection_series i hb (ha t).summable hl hd
    have ht : Extends i b a t d D := hpair
    exact ⟨D,⟨hD,hK,t,d,hd,hr',ht⟩,
      extends_derivative hb ha (localized_memLp hs hh) hl hweak he ht⟩
  obtain ⟨G,hG,hK,he,hpair⟩ := reflection_series i hb (ha 0).summable (localized_memLp hc hr) hc
  have hP : P G := ⟨hG,hK,0,f,hc,hr,hpair⟩
  obtain ⟨F,hF,h⟩ := smooth_of_closed_derivatives P (fun _ h => h.1) (fun _ h => h.2.1) hd hP
  refine ⟨F,hF,?_⟩
  filter_upwards [h] with z hz
  exact fun hi => ((he hi).symm.trans hz.symm)

include H in
/-- The smooth-load consequence of GT 8.13 used in Lemma 2.3.
The representative agrees with the solution only on the positive
side. The zero extension is used for energy estimates, never as
the claimed smooth extension across the boundary. -/
theorem representative (hg : ContDiffOn ℝ ∞ g (Metric.ball p R)) :
    ∃ (V : Set (Box r)) (f : Box r → ℝ), IsOpen V ∧ p ∈ V ∧ ContDiff ℝ ∞ f ∧
      ∀ᵐ z ∂volume.restrict (Metric.ball p R), z ∈ V → 0 < z i → u z = f z := by
  have ht : closedBall p (R/4) ⊆ Metric.ball p (R/2) :=
    closedBall_subset_ball (by linarith [H.radius])
  obtain ⟨η,hη,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_ball isClosed_closedBall ht
  have hK : tsupport η ⊆ closedBall p (R/2) := by
    rw [tsupport,hs]
    exact closure_ball_subset_closedBall
  have hηc : HasCompactSupport η :=
    (isCompact_closedBall p (R/2)).of_isClosed_subset (isClosed_tsupport _) hK
  have hr (x) (m) : Regular i x m (η * u) := by
    by_cases h : x ∈ Metric.ball p R
    · exact (H.all_orders_at hg h m).mul (R := 1) hη.contDiffOn zero_lt_one
    have hx : x ∉ tsupport η :=
      fun hx => h (closedBall_subset_ball (by linarith [H.radius] : R/2 < R) (hK hx))
    obtain ⟨S,hS,ha⟩ := Metric.mem_nhds_iff.mp
      ((isClosed_tsupport η).isOpen_compl.mem_nhds (show x ∈ (tsupport η)ᶜ from hx))
    apply Regular.smooth _ hS
    apply (show ContDiffOn ℝ ∞ (0 : Box r → ℝ) (Metric.ball x S) from contDiffOn_const).congr
    intro z hz
    rw [Pi.mul_apply,image_eq_zero_of_notMem_tsupport (ha hz),zero_mul,Pi.zero_apply]
  obtain ⟨f,hf,h⟩ := smooth_extension hηc.mul_right hr
  refine ⟨Metric.ball p (R/4),f,isOpen_ball,mem_ball_self (by linarith [H.radius]),hf,?_⟩
  filter_upwards [ae_restrict_of_ae (s := Metric.ball p R) h] with z hz
  intro hv hi
  have h' := hz hi
  rw [Pi.mul_apply,(he z).mp (ball_subset_closedBall hv),one_mul] at h'
  exact h'

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
