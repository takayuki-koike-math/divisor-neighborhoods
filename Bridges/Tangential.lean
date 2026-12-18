module

public import Bridges.Levi
public import Bridges.WedgeMass

/-! Complex tangent vectors and the null space used in the boundary formula. -/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior ANNS Set Filter
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {Φ : M → ℝ} {U : Set M} {x : M}
open Coefficients

open Complex Connection

/-- A real tangent vector is complex tangential if its complex line
annihilates the real differential. -/
def ComplexTangent (g : E →L[ℝ] ℝ) (v : E) : Prop := g v = 0 ∧ g (I • v) = 0

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] in
theorem Real11.null_vector {a : Piece E 2} (ha : Real11 a) {v : E}
    (he : ha.hermitian v = 0) (w : E) : a ![v,w] = 0 := by
  have h : (Real11.polar a v w).im = 0 :=
    congrArg (fun t : E →ₗ⋆[ℂ] ℂ => (t w).im) he
  simp only [Real11.polar,sub_im,I_mul_im,ha.real,zero_sub,neg_eq_zero] at h
  exact Complex.ext h (ha.real v w)

/-- Vanishing on the complex tangent hyperplane, including the mixed
evaluations with an arbitrary second vector. -/
def TangentialZero (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [ChartedSpace E M] (Φ : M → ℝ) (x : M) : Prop :=
  ∀ v, ComplexTangent (diff E Φ x) v → ∀ w, levi E Φ x ![v,w] = 0

end DivisorNeighborhoods.Kahler
