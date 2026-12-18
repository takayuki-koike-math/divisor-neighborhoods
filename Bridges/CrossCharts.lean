module

public import Bridges.AtlasDensity

/-!
# Comparison of two real atlases over the same complex manifold

Two witnesses of the Kähler volume can have different real manifold
structures on the open set. Both are locally diffeomorphic to the
complex chart by the inverse function theorem. This recovers the
coordinate change and its determinant directly.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open ANNS ANNS.BoxFormStokes Set Filter MeasureTheory Exterior OrientedAtlasIntegral
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {E X A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [TopologicalSpace X] {c : A → OpenPartialHomeomorph X (Box n)}
    {d : B → OpenPartialHomeomorph X (Box n)} {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] {p : X → M}

namespace Domain

omit [FiniteDimensional ℝ E] in
private theorem factor {f : Box n → Box n} {g : Box n → E} {y : Box n}
    {L : Box n ≃L[ℝ] E} (hc : ContinuousAt f y)
    (hg : ContDiffAt ℝ ∞ g (f y)) (hd : HasFDerivAt g (L : Box n →L[ℝ] E) (f y))
    (hgf : DifferentiableAt ℝ (g ∘ f) y) :
    DifferentiableAt ℝ f y := by
  let e := hg.toOpenPartialHomeomorph g hd (by simp)
  have hx : f y ∈ e.source := hg.mem_toOpenPartialHomeomorph_source hd (by simp)
  have he : HasFDerivAt e.symm (L.symm : E →L[ℝ] Box n) (g (f y)) := by
    change HasFDerivAt e.symm _ (e (f y))
    apply e.hasFDerivAt_symm (e.map_source hx) (f' := L)
    rw [e.left_inv hx]
    exact hd
  apply (he.differentiableAt.comp y hgf).congr_of_eventuallyEq
  filter_upwards [hc.eventually (e.open_source.eventually_mem hx)] with z hz
  exact (e.left_inv hz).symm

omit [FiniteDimensional ℝ E] in
theorem cross (U : Domain E c p) (V : Domain E d p)
    (i : A) (j : B) {y : Box n} (ht : y ∈ ((c i).symm.trans (d j)).source) :
    let t := (c i).symm.trans (d j)
    DifferentiableAt ℝ t y ∧
    fderiv ℝ (patch E p (c i) (p ((c i).symm y))) y =
      (fderiv ℝ (patch E p (d j) (p ((c i).symm y))) (t y)).comp (fderiv ℝ t y) := by
  let x := (c i).symm y
  let t := (c i).symm.trans (d j)
  have hx : x ∈ (d j).source := ht.2
  have hj : t y ∈ (d j).target := (d j).map_source hx
  have hpt : (d j).symm (t y) = x := (d j).left_inv hx
  have he : patch E p (c i) (p x) =ᶠ[𝓝 y] patch E p (d j) (p x) ∘ t := by
    filter_upwards [t.open_source.mem_nhds ht] with u hu
    change chartAt E (p x) (p ((c i).symm u)) =
      chartAt E (p x) (p ((d j).symm ((d j) ((c i).symm u))))
    rw [(d j).left_inv (show (c i).symm u ∈ (d j).source from hu.2)]
  have hd := V.smooth j (t y) hj
  have hj' : HasFDerivAt (patch E p (d j) (p ((d j).symm (t y))))
      (V.iso j hj : Box n →L[ℝ] E) (t y) := (hd.differentiableAt (by simp)).hasFDerivAt
  rw [hpt] at hd hj'
  have hi := (U.smooth i y ht.1).differentiableAt (by simp)
  have hdiff := factor (t.continuousAt ht) hd hj' (hi.congr_of_eventuallyEq he.symm)
  refine ⟨hdiff,?_⟩
  change fderiv ℝ (patch E p (c i) (p x)) y = _
  rw [he.fderiv_eq,fderiv_comp y hj'.differentiableAt hdiff]

theorem cross_top (U : Domain E c p) (V : Domain E d p)
    (a : X → Total E) (i : A) (j : B) {y : Box n}
    (hy : y ∈ ((c i).symm.trans (d j)).source) :
    let t := (c i).symm.trans (d j)
    topIn p c a i y = (fderiv ℝ t y).det • topIn p d a j (t y) := by
  let t := (c i).symm.trans (d j)
  have hp : (d j).symm (t y) = (c i).symm y := (d j).left_inv hy.2
  let w := p ((c i).symm y)
  let g := pull (fderiv ℝ (patch E p (d j) w) (t y)) (a ((c i).symm y))
  have hb : (Pi.basisFun ℝ (Fin (n+1)) : Fin (n+1) → Box n) = frame n := by
    ext r l
    simp [Pi.basisFun_apply,frame]
  have H := OrientedTopForm.pullback_coefficient (Pi.basisFun ℝ (Fin (n+1)))
    (part (n+1) g).toAlternatingMap (fderiv ℝ t y).toLinearMap
  rw [hb] at H
  change topIn p c a i y = _ • topIn p d a j (t y)
  rw [topIn,topIn,(U.cross V i j hy).2,← pull_comp,part_pull,hp]
  exact H

end Domain
end DivisorNeighborhoods.Kahler
