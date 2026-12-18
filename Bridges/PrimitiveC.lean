module

public import Bridges.Primitives
public import Bridges.Conjugate

/-!
# The complex-structure transform in degree 2n−1
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Forms ANNS ANNS.ChartTangentMaps Set Filter
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {E X A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [TopologicalSpace X] [ChartedSpace (BoxFormStokes.Model n) X]
    {c : A → OpenPartialHomeomorph X (BoxFormStokes.Model n)}
    (C : OrientedAtlasIntegral.OrientedCover c)

open ANNS.ManifoldExteriorDerivative
namespace PointFrames
variable (L : PointFrames n X E)

open TopologicalSpace
variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {ι : Type} [Fintype ι] [DecidableEq ι]

theorem coeff_turn (b : X → E ≃ₗ[ℂ] (ι → ℂ)) (hd : 2 * Fintype.card ι = n+1)
    (hr : ∀ x, Real11 (omega (b x))) (a : X → Total E) :
    L.coefficient c (turn X E a) = L.coefficient c a := by
  funext i y
  let x := (c i).symm y
  let e := (Pi.basisFun ℝ (Fin (n+1))).map (L x).toLinearEquiv
  change part (n+1) (pull (L.tangent (c i) y) (pull (Connection.J E) (a x))) _ =
    part (n+1) (pull (L.tangent (c i) y) (a x)) _
  rw [part_pull,part_pull (L.tangent _ _),top_J (b x) e hd (hr x)]


theorem primitiveC (b : X → E ≃ₗ[ℂ] (ι → ℂ)) (hd : 2 * Fintype.card ι = n+1)
    (hr : ∀ x, Real11 (omega (b x))) {a t : X → Total E} (h : (L.pair C).c.graph a t)
    (K : Compacts X) (hs : support a ⊆ K) :
    ∃ η : Atlas.TestForm c K, ∀ i y, y ∈ (c i).target →
      L.coefficient c t i y = derivativeCoefficients c η.form i y := by
  have hz := L.smul (show L.Derivative c (turn X E a) (scale • turn X E t) from h) scale⁻¹
  rw [inv_smul_smul₀ scale_ne] at hz
  rw [← L.coeff_turn b hd hr t]
  exact L.primitive hz K (by rw [support_scale _ (inv_ne_zero scale_ne),support_turn]; exact hs)

end PointFrames
end DivisorNeighborhoods.Kahler
