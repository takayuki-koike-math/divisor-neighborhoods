module

public import Bridges.TracePoincareComparisonV7
public import ANNS.ChapterI.EllipticSmoothLimit

/-!
# The flat boundary problem in Lemma 2.3

The equation holds on the positive side only. The approximating functions
vanish locally on the other side including the face. Their gradients are
Cauchy on the entire ball.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open Set Filter MeasureTheory Kahler
open ANNS.ChapterIII ComplexTangent ANNS.OrientedAtlasIntegral
open scoped Topology Manifold ContDiff NNReal ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

local notation "Box" => ANNS.BoxFormStokes.Model

open ANNS.EllipticLocal ANNS.SmoothFields ANNS.CoordinatePDE

variable {r : ℕ}

/-- The matrix and the load both include the volume density. -/
structure HalfBallProblem (i : Fin (r+1)) (p : Box r) (R : ℝ)
    (A : Fin (r+1) → Fin (r+1) → Box r → ℝ) (g : Box r → ℝ)
    (v : ℕ → Box r → ℝ) (u : Box r → ℝ) : Prop where
  radius : 0 < R
  coeff : ∀ j k, ContDiffOn ℝ ∞ (A j k) (Metric.ball p R)
  positive : ∀ z ∈ Metric.closedBall p R, (Matrix.of fun j k => A j k z).PosDef
  elliptic : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Metric.closedBall p R, ∀ w : Box r →L[ℝ] ℝ,
    ‖w‖ ^ 2 ≤ B * Poincare.quadratic A z w
  load : MemLp g 2 (volume.restrict (Metric.ball p R))
  smooth : ∀ a, ∀ z ∈ Metric.closedBall p R, ContDiffAt ℝ ∞ (v a) z
  zero : ∀ a, ∀ z ∈ Metric.ball p R, z i ≤ 0 → v a =ᶠ[𝓝 z] 0
  scalar : Tendsto (fun q : ℕ × ℕ => ∫ z in Metric.ball p R,
    (v q.1 z - v q.2 z)^2) atTop (𝓝 0)
  energy : Tendsto (fun q : ℕ × ℕ => ∫ z in Metric.ball p R,
    ‖fderiv ℝ (v q.1 - v q.2) z‖^2) atTop (𝓝 0)
  limit : ∀ᵐ z ∂volume.restrict (Metric.ball p R), Tendsto (fun a => v a z) atTop (𝓝 (u z))
  dual : ∀ φ : Box r → ℝ, ContDiff ℝ ∞ φ →
    tsupport φ ⊆ Metric.ball p R ∩ {z | 0 < z i} → HasCompactSupport φ →
    Tendsto (fun a => ∫ z in Metric.ball p R, v a z * Divergence.realOp A φ z)
      atTop (𝓝 (∫ z in Metric.ball p R, g z * φ z))

end DivisorNeighborhoods.Trace.Tensor
