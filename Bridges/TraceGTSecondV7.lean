module

public import Bridges.TraceGTEstimateV7
public import Bridges.TraceGTMixedV7
public import Bridges.TraceGTHessianV7
public import Bridges.TraceGTRieszV7

/-!
# The H² step of the boundary regularity argument in Lemma 2.3

A single L² representative works arbitrarily close to the face. In
particular there is no lower bound on the distance of the support of
the test to that face. The pure normal derivative is only identified
on the positive side, as required for the Dirichlet problem.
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
local notation "μB" => volume.restrict (Metric.ball p R)

include H in
/-- The tangential test controls the mixed derivatives on the entire
smaller ball, including the zero extension. -/
theorem mixed_weak_bound :
    ∃ C : ℝ, ∀ j ≠ i, ∀ k, ∀ φ : Box r → ℝ, ContDiff ℝ ∞ φ →
      tsupport φ ⊆ Metric.ball p (R/4) → HasCompactSupport φ →
      |∫ z in B, u z * partialR j (partialR k φ) z| ≤ C * Real.sqrt (∫ z in B, (φ z)^2) := by
  obtain ⟨_,hη,he,_,hb⟩ := H.tangential_estimate
  exact H.mixed_bound hη he hb

include H in
/-- Local boundary H² regularity with an L² right hand side. -/
theorem second_weak :
    ∀ j k, ∃ w : Lp ℝ 2 μB, ∀ φ : Box r → ℝ, ContDiff ℝ ∞ φ →
      tsupport φ ⊆ Metric.ball p (R/4) ∩ {z | 0 < z i} → HasCompactSupport φ →
      (∫ z in B, u z * partialR j (partialR k φ) z) = ∫ z in B, w z * φ z :=
  H.hessian_representatives (H.hessian_bound H.mixed_weak_bound)

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
