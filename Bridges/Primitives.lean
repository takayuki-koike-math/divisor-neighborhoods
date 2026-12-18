module

public import Bridges.AtlasDifferential
public import Bridges.ReadTop

/-!
# The ANNS primitive for d

The penultimate component of the form itself is used for d.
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

def component (j : ℕ) (a : X → Total E) :
    Section (E := BoxFormStokes.Model n) (M := X) j :=
  fun x => (part j (a x)).compContinuousLinearMap (L x).toContinuousLinearMap

theorem component_chart (d : OpenPartialHomeomorph X (BoxFormStokes.Model n))
    (j : ℕ) (a : X → Total E) :
    coordinate d (L.component j a) = part j ∘ L.coord d a := by
  funext y
  change _ = part j (pull (L.tangent d y) (a (d.symm y)))
  rw [part_pull]
  rfl

def coefficient (c : A → OpenPartialHomeomorph X (BoxFormStokes.Model n)) (a : X → Total E)
    (i : A) (y : BoxFormStokes.Model n) : ℂ :=
  part (n+1) (L.coord (c i) a y) (BoxFormStokes.frame n)

theorem smooth_part {a b : X → Total E} (h : L.Derivative c a b) (j : ℕ) (i : A) :
    ContDiffOn ℝ ∞ (coordinate (c i) (L.component j a)) (c i).target := by
  rw [L.component_chart]
  exact fun y hy => ((h i y hy).smooth j).contDiffWithinAt

theorem primitive {a b : X → Total E} (h : L.Derivative c a b)
    (K : Compacts X) (hs : support a ⊆ K) :
    ∃ η : Atlas.TestForm c K, ∀ i y, y ∈ (c i).target →
      L.coefficient c b i y = derivativeCoefficients c η.form i y := by
  have hz (x : X) (hx : x ∉ K) : L.component n a x = 0 := by
    have he : a x = 0 := by
      by_contra hne
      exact hx (hs (subset_closure hne))
    rw [component,he,map_zero]
    rfl
  refine ⟨⟨L.component n a,L.smooth_part h n,hz⟩,fun i y hy => ?_⟩
  change part (n+1) (L.coord (c i) b y) _ = extDeriv (coordinate (c i) (L.component n a)) y _
  rw [(h i y hy).degree,L.component_chart]

end PointFrames
end DivisorNeighborhoods.Kahler
