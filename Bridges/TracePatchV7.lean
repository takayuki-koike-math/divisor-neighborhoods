module

public import Bridges.TraceChartFormsV7

/-!
# Coordinates of the patches in (2.8)

Compare an ANNS chart on a trivializing open with the chosen chart
on the ambient manifold.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.PL
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed AnalyticGeometry Integration Source
open Lelong DivisorCurrent Plurisubharmonic.Representation
open scoped Topology Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X]

/-- The coordinates used by the local integration chart. -/
def Patch.coordinate (P : Patch n X) (q : P.R.space) : X → H n :=
  Function.extend (P.chartPoint q) Subtype.val (fun _ => 0)

theorem Patch.coordinate_apply (P : Patch n X) (q : P.R.space)
    (z : Lelong.domain P.h P.a q) : P.coordinate q (P.chartPoint q z) = z.val :=
  (P.chartEmbedding q).injective.extend_apply _ _ z

/-- The coordinate change from the chosen manifold chart to the ANNS patch. -/
def Patch.Compatible (P : Patch n X) [ChartedSpace (H n) X] : Prop :=
  ∀ (q : P.R.space) (z : Lelong.domain P.h P.a q),
    let x := P.chartPoint q z
    AnalyticAt ℂ (P.coordinate q ∘ (chartAt (H n) x).symm) (chartAt (H n) x x) ∧
      Function.Bijective (fderiv ℝ (P.coordinate q ∘ (chartAt (H n) x).symm)
        (chartAt (H n) x x))

variable {A : Atlas X}

private theorem compatible_of_lift (h : A.Pure n) (P : Patch n X)
    (ha : P.h.chart.atlas.Equivalent (Atlas.Lift.atlas A P.emb.isLocalHomeomorph)) :
    letI := h.charted
    P.Compatible := by
  let := h.charted
  intro q z
  let p := (P.a.coord q).symm z
  let x := P.j p
  let l := P.emb.isLocalHomeomorph
  let F := l.localInverseAt p
  let a : ComplexGeometry.Chart X := ⟨n,h.coord x⟩
  let b : ComplexGeometry.Chart P.R.space := ⟨n,P.a.coord q⟩
  have hF : x ∈ F.source := l.apply_self_mem_localInverseAt_source
  have hp : F x = p := l.localInverseAt_apply_self
  have hx : x ∈ a.e.source := h.mem x
  have hb : F x ∈ b.e.source := by
    rw [hp]
    exact (P.a.coord q).map_target z.property
  have hj : P.j ∘ F =ᶠ[𝓝 x] id := by
    filter_upwards [F.open_source.mem_nhds hF] with y hy
    exact l.apply_localInverseAt_of_mem hy
  have hf : a.RegularAt b F x :=
    (Atlas.coordinates (F := F) (h.admitted x) (P.a.admitted q) hx hb).mp
      ((ha.2 (F x)).comp (Atlas.Lift.inverse A l p hF))
  have hg : b.RegularAt a P.j (F x) :=
    (Atlas.coordinates (F := P.j) (P.a.admitted q) (h.admitted x) hb
      (show P.j (F x) ∈ a.e.source by rwa [show P.j (F x) = x from hj.self_of_nhds])).mp
        (((Atlas.Lift.projection A l).comp ha.1) (F x))
  have hi := (ComplexGeometry.Chart.deriv_left_inverse hf hg hx hb hj).injective
  have hs := LinearMap.surjective_of_injective (f := (a.deriv b F x).toLinearMap) hi
  have he : a.coord b F =ᶠ[𝓝 (a.e x)] P.coordinate q ∘ a.e.symm := by
    filter_upwards [(a.e.tendsto_symm hx).eventually hj,
      (a.e.tendsto_symm hx).eventually
        (hf.1.eventually (b.e.open_source.eventually_mem hb))] with w hw hw'
    let t : Lelong.domain P.h P.a q :=
      ⟨b.e (F (a.e.symm w)),b.e.map_source hw'⟩
    have ht : P.chartPoint q t = a.e.symm w :=
      (congrArg P.j (b.e.left_inv hw')).trans hw
    exact (P.coordinate_apply q t).symm.trans (congrArg (P.coordinate q) ht)
  refine ⟨hf.2.congr he,?_⟩
  change Function.Bijective (fderiv ℝ (P.coordinate q ∘ a.e.symm) (a.e x))
  rw [← he.fderiv_eq,(hf.2.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact ⟨hi,hs⟩

variable [T2Space X] [SigmaCompactSpace X]

/-- The ANNS atlas reconstructed from the open set has the same holomorphic
charts as the atlas obtained by restricting the ambient charts. -/
theorem openPatch_compatible (h : A.Pure n) (V : Opens X) :
    letI := h.charted
    (openPatch h V).Compatible := by
  let := h.charted
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let B := Atlas.Lift.atlas A V.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  let g : IsComplexManifold B.object := B.manifold
  let e := Reconstruction.iso g.chart.patches
  apply compatible_of_lift h
  exact ⟨Atlas.regular_of_morphism (A := g.chart.atlas) (B := B) e.hom,
    Atlas.regular_of_morphism (A := B) (B := g.chart.atlas) e.inv⟩

/-- The charts used for the local divisor equations satisfy this compatibility. -/
theorem frame_compatible {I : Type} {U : I → Set X} {Y : Set X} (h : A.Pure n) :
    letI := h.charted
    ∀ {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U} (e : Equations Y L)
      (i : I), (frame h e i).patch.Compatible := by
  let := h.charted
  intro L e i
  exact openPatch_compatible h ⟨U i,L.isOpen i⟩

end DivisorNeighborhoods.Trace.PL
