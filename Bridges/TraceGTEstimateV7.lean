module

public import Bridges.TraceGTBoundV7
public import Bridges.TraceGTDiagonalV7

/-!
# The tangential estimate in the boundary chart of Lemma 2.3

The constant for the difference quotient is independent of the
displacement. The threshold in the approximating sequence may depend
on the displacement, which is fixed before taking this limit.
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


include H in
theorem tangential_estimate :
    ∃ η : Box r → ℝ, ContDiff ℝ ∞ η ∧ (∀ z ∈ Metric.ball p (R/4), η z = 1) ∧
    tsupport η ⊆ Metric.ball p (R/2) ∧
    ∃ L : ℝ, 0 ≤ L ∧ ∀ h : Box r, h i = 0 → 0 < ‖h‖ → ‖h‖ < R/4 →
      ∀ᶠ a in atTop, (∫ z in Metric.ball p (R/2),
        η z ^ 2 * ‖fderiv ℝ (forward h (v a)) z‖ ^ 2) ≤ L := by
  have hsub : closedBall p (R/4) ⊆ Metric.ball p (3*R/8) :=
    closedBall_subset_ball (by linarith [H.radius])
  obtain ⟨η,hη,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_ball isClosed_closedBall hsub
  have ht : tsupport η ⊆ Metric.ball p (R/2) := by
    rw [tsupport,hs]
    exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith [H.radius]))
  exact ⟨η,hη,fun z hz => (he z).mp (ball_subset_closedBall hz),ht,
    H.tangential_bound hη ht (fun _ hi _ hh => H.tangential_diagonal hi hh hη ht)⟩

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
