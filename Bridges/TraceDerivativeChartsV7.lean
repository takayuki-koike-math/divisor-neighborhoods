module

public import Bridges.LocalPull
public import Bridges.CrossCharts

/-!
# Exterior derivatives in the boundary charts of Lemma 2.3

The ANNS smooth pullback formula applies separately to each homogeneous
term. This transfers the exterior derivative from the original Kähler
charts to the real charts adapted to a regular level.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS ANNS.BoxFormStokes ANNS.OrientedAtlasIntegral ANNS.ManifoldExteriorDerivative
open Kahler Exterior Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000

local notation "Box" => ANNS.BoxFormStokes.Model

namespace Faces

variable {r : ℕ}

private theorem pull_germ {y : Box r} {f : Box r → Box r}
    (hf : ContDiffAt ℝ ∞ f y) {a : Box r → Total (Box r)} {b : Total (Box r)}
    (ha : GermD (f y) a b) :
    GermD y (fun z => pull (fderiv ℝ f z) (a (f z))) (pull (fderiv ℝ f y) b) := by
  induction ha with
  | @single p η hη =>
    have h := GermD.single (FormPullback.pullback_contDiffAt f η hf hη)
    unfold FormPullback.pullback at h
    rw [extDeriv_pullback (hη.differentiableAt (by simp)) hf (by simp)] at h
    simp only [Function.comp_apply,pull_put]
    exact h
  | sum _ _ h g =>
    simp only [Pi.add_apply,map_add]
    exact h.sum g
  | localize _ h ih =>
    apply ih.localize
    filter_upwards [hf.continuousAt.eventually h] with z hz
    rw [hz]

variable {X E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace (Box r) X] [ChartedSpace E X]
    {c : A → OpenPartialHomeomorph X (Box r)} {d : B → OpenPartialHomeomorph X (Box r)}
    (U : Domain E c (id : X → X)) (C : OrientedCover c)
    (V : Domain E d (id : X → X)) (D : OrientedCover d)

private theorem coord_change (a : X → Total E)
    (i : A) (j : B) {y : Box r} (hy : y ∈ ((d j).symm.trans (c i)).source) :
    let f := (d j).symm.trans (c i)
    (V.frames D).coord (d j) a y =
      pull (fderiv ℝ f y) ((U.frames C).coord (c i) a (f y)) := by
  let f := (d j).symm.trans (c i)
  have ht : f y ∈ (c i).target := (c i).map_source hy.2
  have hxy : (c i).symm (f y) = (d j).symm y := (c i).left_inv hy.2
  change pull ((V.frames D).tangent (d j) y) (a ((d j).symm y)) =
    pull (fderiv ℝ f y) (pull ((U.frames C).tangent (c i) (f y)) (a ((c i).symm (f y))))
  rw [V.tangent D j hy.1,U.tangent C i ht,hxy,(V.cross U j i hy).2,pull_comp]

/-- The same point field and its derivative can be read on the new cover. -/
theorem derivative_change {a b : X → Total E}
    (h : (U.frames C).Derivative c a b) : (V.frames D).Derivative d a b := by
  intro j y hy
  obtain ⟨i,hi⟩ := C.covers ((d j).symm y)
  let f := (d j).symm.trans (c i)
  have ht : y ∈ f.source := ⟨hy,hi⟩
  have hf : ContDiffAt ℝ ∞ f y :=
    (SmoothChartLocalLp.transition_smooth (d j) (c i) (D.smooth j)
      (C.smooth i)).contDiffAt (f.open_source.mem_nhds ht)
  rw [coord_change U C V D b i j ht]
  apply (pull_germ hf (h i (f y) ((c i).map_source hi))).localize
  filter_upwards [f.open_source.eventually_mem ht] with z hz
  exact (coord_change U C V D a i j hz).symm

end Faces
end DivisorNeighborhoods.Trace
