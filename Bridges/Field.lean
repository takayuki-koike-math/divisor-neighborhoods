module

public import Bridges.Domain
public import Bridges.LocalPull

/-!
# A local rule for representing derivatives

To compute the exterior derivative, it suffices to transform the original
form on overlaps and compute its derivative in the point chart. The result
is a graph equality in *all* the ANNS charts.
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

open ANNS.BoxFormStokes
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] {p : X → M}

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
    {j : ℕ}


def field (p : X → M) (a : M → E → Piece E j) : X → Total E :=
  fun x => put (a (p x) (chartAt E (p x) (p x)))

def center (a : M → E → Piece E j) (z : M) := a z (chartAt E z z)

namespace Domain
variable (U : Domain E c p) {a : M → E → Piece E j}

theorem chart_field (hp : Continuous p)
    (ha : ∀ x z, p x ∈ (chartAt E z).source →
      center a (p x) = (a z (chartAt E z (p x))).compContinuousLinearMap (change E (p x) z))
    (i : A) {y : Model n} (hy : y ∈ (c i).target) :
    let z := p ((c i).symm y)
    (U.frames C).coord (c i) (field p a) =ᶠ[𝓝 y]
      put ∘ FormPullback.pullback (patch E p (c i) z) (a z) := by
  let z := p ((c i).symm y)
  have hs : ∀ᶠ t in 𝓝 y, p ((c i).symm t) ∈ (chartAt E z).source :=
    (hp.continuousAt.comp (x := y) ((c i).continuousAt_symm hy)).eventually
      ((chartAt E z).open_source.eventually_mem (mem_chart_source E z))
  filter_upwards [hs,(c i).open_target.mem_nhds hy] with t ht ht'
  change pull ((U.frames C).tangent (c i) t) (put (center a (p ((c i).symm t)))) =
    put ((a z (chartAt E z (p ((c i).symm t)))).compContinuousLinearMap
      (fderiv ℝ (patch E p (c i) z) t))
  rw [pull_put,ha _ z ht,U.change_tangent C hp i ht' ht]
  rfl

theorem chart_derivative (hp : Continuous p)
    (ha : ∀ x z, p x ∈ (chartAt E z).source →
      center a (p x) = (a z (chartAt E z (p x))).compContinuousLinearMap (change E (p x) z))
    (hs : ∀ x, ContDiffAt ℝ ∞ (a (p x)) (chartAt E (p x) (p x)))
    {t : X → Piece E (j+1)}
    (ht : ∀ x, extDeriv (a (p x)) (chartAt E (p x) (p x)) = t x) :
    (U.frames C).Derivative c (field p a) (put ∘ t) := by
  intro i y hy
  apply (U.frames C).pull_at (U.smooth i y hy) (hs ((c i).symm y))
    (U.chart_field C hp ha i hy)
  let x := (c i).symm y
  change pull ((U.frames C).tangent (c i) y) (put (t x)) =
    put ((extDeriv (a (p x)) (chartAt E (p x) (p x))).compContinuousLinearMap _)
  rw [pull_put,ht,U.tangent C i hy]

end Domain
end DivisorNeighborhoods.Kahler
