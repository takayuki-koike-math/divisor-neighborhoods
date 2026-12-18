module

public import Bridges.Primitives
public import ANNS.ChapterI.ManifoldExteriorPullbackSmooth

/-!
# Smooth local pullback and closedness of exact homogeneous forms

Each identity need only hold as a germ at the chosen point. The
differential of an exact form vanishes by the ordinary chart identity.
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

namespace PointFrames
variable (L : PointFrames n X E) {j : ℕ}


/-- Compute a derivative in a single chart by pulling back a germ. -/
theorem pull_at {a t : X → Total E} {d : OpenPartialHomeomorph X (Model n)}
    {y : Model n} {f : Model n → E} {η : E → Piece E j}
    (hf : ContDiffAt ℝ ∞ f y) (hη : ContDiffAt ℝ ∞ η (f y))
    (ha : L.coord d a =ᶠ[𝓝 y] put ∘ FormPullback.pullback f η)
    (ht : L.coord d t y = put ((extDeriv η (f y)).compContinuousLinearMap (fderiv ℝ f y))) :
    GermD y (L.coord d a) (L.coord d t y) := by
  have he := GermD.single (FormPullback.pullback_contDiffAt f η hf hη)
  unfold FormPullback.pullback at he
  rw [extDeriv_pullback (hη.differentiableAt (by simp)) hf (by simp)] at he
  rw [ht]
  exact he.localize ha.symm

/-- The square of d on exact forms of a known degree. -/
theorem square {a : X → Total E} {t : X → Piece E (j+1)}
    (h : L.Derivative c a (put ∘ t)) : L.Derivative c (put ∘ t) 0 := by
  intro i y hy
  let d := c i
  let g := part j ∘ L.coord d a
  have hs : ContDiffOn ℝ ∞ g d.target := fun z hz => ((h i z hz).smooth j).contDiffWithinAt
  have hs' := (ExteriorDerivative.contDiffOn_extDeriv _ ℂ j d.open_target hs).contDiffAt
    (d.open_target.mem_nhds hy)
  have ht := GermD.single hs'
  rw [extDeriv_extDeriv_apply (hs.contDiffAt (d.open_target.mem_nhds hy)) (by simp),map_zero] at ht
  rw [map_zero,Pi.zero_apply]
  apply ht.localize
  filter_upwards [d.open_target.mem_nhds hy] with z hz
  change put (extDeriv g z) = L.coord d (put ∘ t) z
  rw [show extDeriv g z = _ from ((h i z hz).degree j).symm]
  change put (part (j+1) (pull (L.tangent d z) (put (t (d.symm z))))) =
    pull (L.tangent d z) (put (t (d.symm z)))
  rw [pull_put,part_put]

end PointFrames
end DivisorNeighborhoods.Kahler
