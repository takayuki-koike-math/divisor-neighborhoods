module

public import Bridges.EdgeLocalNorm

/-!
# The local canonical section in the total space of the ANNS pullback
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


variable (hd : Weil.Effective D) (m : (lineOver A D O).data.Metric)

theorem over_zero :
    Shrink.inside O (supportOf A D) = {x | sectionOver hd O x = 0} :=
  Set.ext fun x => (canonical_zero A hd x.val).symm

include h in
theorem over_continuous :
    Continuous (fun x : O => (⟨x,sectionOver hd O x⟩ :
      TotalSpace (H 1) (lineOver A D O).V)) := by
  let := (Atlas.open_pure h O).charted
  let G := choose A hd
  let E := G.localEquations h O
  let C := G.openLineCharts h O
  let P := (lineOver A D O).data
  let σ := sectionOver hd O
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨i,hi⟩ := G.localCover h O x
  let e := P.e (C.idx i)
  have he (y : O) (hy : y ∈ G.localBase h O i) :
      (⟨y,σ y⟩ : TotalSpace (H 1) (lineOver A D O).V) ∈ e.source :=
    e.mem_source.mpr (C.inside i hy)
  apply (e.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left
    (mem_of_superset (((G.openCocycle h O).isOpen i).mem_nhds hi) (fun y => he y))).mpr
  have hr := (E.hol i).continuousOn.continuousAt (((G.openCocycle h O).isOpen i).mem_nhds hi)
  have hc : ContinuousAt (fun y : O => (y,fun _ : Fin 1 => E.w i y)) x :=
    continuousAt_id.prodMk_nhds (continuousAt_pi.mpr fun _ => hr)
  apply hc.congr_of_eventuallyEq
  filter_upwards [((G.openCocycle h O).isOpen i).eventually_mem hi] with y hy
  refine Prod.ext (e.proj_toFun _ (he y hy)) ?_
  change (P.e (C.idx i) ⟨y,σ y⟩).2 = _
  rw [← P.read_apply (C.inside i hy)]
  funext j
  fin_cases j
  exact G.section_coordinates h O i hy

abbrev overMetric :
    letI := Native.group (lineOver A D O).data
    letI := Native.normed (lineOver A D O).data
    ContinuousMetric (H 1) (lineOver A D O).V :=
  Native.continuousMetric (lineOver A D O).data m

theorem over_potential :
    letI := Native.group (lineOver A D O).data
    letI := Native.normed (lineOver A D O).data
    potential (overMetric O m) (sectionOver hd O) = weightOver O hd m :=
  rfl

end WeilFrames
end DivisorNeighborhoods.Lecture
