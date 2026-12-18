module

public import Bridges.OpenLevels
public import Bridges.LectureKahler
public import ANNS.ChapterIII.LiftImmersion

/-!
# The Kähler form on the restricted ANNS atlas

ANNS defines its open atlas by lifting through a local homeomorphism.
Mathlib restricts the charts to the whole open set. Their sources can
differ, but the forward coordinates and the inverse germs agree.
Consequently both conventions give the same tangent coefficients.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open Filter Set Kahler
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open ANNS.ChapterIII ComplexTangent ComplexGeometry Atlas Atlas.Pure
open ANNS.ManifoldExteriorDerivative
open Bidegree Fundamental
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    (h : A.Pure n) {O : TopologicalSpace.Opens X}

/-- The forward coordinates agree as functions, even away from the center. -/
theorem open_coord (x y : O) : (Atlas.open_pure h O).coord x y = h.coord x.val y.val := by
  let e := O.isOpenEmbedding'.isLocalHomeomorph
  have eq : (Atlas.open_pure h O).coord x =
      (e.localInverseAt x).symm.trans (h.coord x.val) := by
    have hx : (A.chart x.val).dim = n := h x.val
    change (hx ▸ (e.localInverseAt x).symm.trans (A.chart x.val).e :
      OpenPartialHomeomorph O (H n)) = _
    unfold Atlas.Pure.coord
    generalize_proofs hp
    generalize A.chart x.val = a at *
    cases hx
    rfl
  rw [eq]
  exact congrArg (h.coord x.val) (congrFun (e.localInverseAt_symm x) y)

theorem open_admitted (y : O) :
    letI := h.charted
    (A.openAtlas O).Admits ⟨n,chartAt (H n) y⟩ := by
  let := h.charted
  let e := O.isOpenEmbedding'.isLocalHomeomorph
  let c := chartAt (H n) y
  let d := h.coord y.val
  intro x hx
  have hx' : x.val ∈ d.source := hx.2
  obtain ⟨h₁,h₂⟩ := h.admitted y.val x.val hx'
  constructor
  · refine ⟨continuousAt_id,?_⟩
    change AnalyticAt ℂ (c ∘ (Lift.chart A e x).e.symm) ((Lift.chart A e x).e x)
    rw [Lift.coord]
    apply h₁.2.congr
    filter_upwards [Lift.near A e (Lift.mem A e x)] with z hz
    exact congrArg d hz.symm
  · refine ⟨continuousAt_id,?_⟩
    change AnalyticAt ℂ ((Lift.chart A e x).e ∘ c.symm) (c x)
    apply h₂.2.congr
    filter_upwards [c.open_target.eventually_mem (c.map_source hx)] with z hz
    have hs : (c.symm z).val ∈ d.source := (c.map_target hz).2
    have he : d (c.symm z).val = z := c.right_inv hz
    have he' : (c.symm z).val = d.symm z :=
      (d.left_inv hs).symm.trans (congrArg d.symm he)
    exact ((Lift.coord A e x _).trans (congrArg (A.chart x.val).e he')).symm

end DivisorNeighborhoods.Lecture
