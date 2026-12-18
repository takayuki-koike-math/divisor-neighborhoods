module

public import Bridges.EdgePullLine

/-!
# Local frames for the ANNS pullback and its canonical section
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Ueda Kahler Filter Set TopologicalSpace
open scoped Topology Manifold ContDiff ComplexOrder ComplexConjugate TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000

open Bundle
open ANNS.HermitianMetric ANNS.ChapterII.Ringed
namespace WeilFrames
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {n : ℕ} {D : Weil.Divisor A.object}
    (F : WeilFrames A D) (h : A.Pure n) (O : Opens X)


def displayIndex (i : X) : (line A D).data.Display :=
  (F.lineCharts h).display i i

theorem display_base (i : X) {x : O} (hx : x ∈ F.localBase h O i) :
    x.val ∈ (F.displayIndex h i).base := ⟨hx.2,hx.1⟩

theorem read_on (i : X) {x : O} (hx : x ∈ F.localBase h O i) (v : (line A D).V x.val) :
    (lineOver A D O).data.read (F.displayIndex h i) x v =
      (line A D).data.read (F.localEq i).chart x.val v := by
  have hb := F.display_base h O i hx
  exact (((line A D).data.baseCoordinates (inclusion_hol A O)).read_eq
    (i := F.displayIndex h i) (x := x) hb v).trans
      ((F.lineCharts h).read (i := i) hx.1 i v)

/-- The chosen local frames on O have exactly the original transition
functions, including along the support. -/
def openLineCharts :
    LineCharts (Atlas.open_pure h O) (lineOver A D O).data (F.openCocycle h O) where
  cover := F.localCover h O
  idx := F.displayIndex h
  inside i _ hi := F.display_base h O i hi
  transition := by
    intro i j x hx v
    rw [F.read_on h O i hx.1,F.read_on h O j hx.2]
    exact F.read_transition i j x.val ⟨hx.1.1,hx.2.1⟩ v

abbrev sectionOver (hd : Weil.Effective D) (O : Opens X) (x : O) :
    (lineOver A D O).V x := canonicalAt A hd x.val

theorem section_coordinates (i : X) {x : O} (hi : x ∈ F.localBase h O i) :
    letI := (Atlas.open_pure h O).charted
    (lineOver A D O).data.read ((F.openLineCharts h O).idx i) x
      (sectionOver F.effective O x) 0 = (F.localEquations h O).w i x := by
  let := (Atlas.open_pure h O).charted
  change (lineOver A D O).data.read (F.displayIndex h i) x _ 0 = _
  rw [F.read_on h O i hi]
  exact F.canonical_coordinates i hi.1

/-- Base change of a chosen global metric to O in the ANNS category. -/
def restrictMetric (m : (line A D).data.Metric) : (lineOver A D O).data.Metric := by
  let := h.charted
  let g := Atlas.open_pure h O
  let := g.charted
  let R := (F.lineCharts h).reference m
  apply (F.openLineCharts h O).metric
  exact {
    r := fun i => R.r i ∘ Subtype.val
    pos := fun i x hi => R.pos i _ hi.1
    smooth := fun i => (R.smooth i).comp (inclusion_smooth h O).2.contMDiffOn (fun _ hx => hx.1)
    change := fun i j x hx => R.change i j x.val ⟨hx.1.1,hx.2.1⟩ }

/-- No normalization factor appears on restriction. -/
theorem restrictMetric_apply (m : (line A D).data.Metric) (x : O) (u v : (line A D).V x.val) :
    (F.restrictMetric h O m).form x u v = m.form x.val u v := by
  let := h.charted
  let := (Atlas.open_pure h O).charted
  obtain ⟨i,hi⟩ := F.localCover h O x
  have hr := (F.lineCharts h).metric_reference_apply m x.val u v
  rw [← hr]
  unfold restrictMetric LineCharts.metric
  dsimp only
  rw [LineCharts.pair_apply _ _ hi,LineCharts.pair_apply _ _ hi.1]
  dsimp only [openLineCharts]
  rw [F.read_on h O i hi,F.read_on h O i hi]
  rfl

end WeilFrames
end DivisorNeighborhoods.Lecture
