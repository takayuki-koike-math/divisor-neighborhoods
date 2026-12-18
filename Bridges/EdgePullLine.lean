module

public import Bridges.EdgePicard

/-!
# The divisor line in the ANNS open atlas

Use ANNS base change along the inclusion, so a smooth metric need only
be given on the open set under consideration. The fibers of the pulled
line are definitionally the original fibers.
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


omit [T2Space X] [SecondCountableTopology X] in
theorem inclusion_smooth :
    letI := h.charted
    letI := (Atlas.open_pure h O).charted
    ContMDiff 𝓘(ℂ,H n) 𝓘(ℂ,H n) ∞ (Subtype.val : O → X) ∧
      ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ,H n) ∞ (Subtype.val : O → X) := by
  let := h.charted
  let g := Atlas.open_pure h O
  let := g.charted
  have he (x : O) : h.coord x.val ∘ Subtype.val ∘ (g.coord x).symm =ᶠ[𝓝 (g.coord x x)] id := by
    filter_upwards [(g.coord x).open_target.eventually_mem ((g.coord x).map_source (g.mem x))]
      with z hz
    exact (open_coord h x ((g.coord x).symm z)).symm.trans ((g.coord x).right_inv hz)
  constructor
  · exact fun x => contMDiffAt_iff.mpr ⟨continuous_subtypeVal.continuousAt,
      ((contDiffAt_id (𝕜 := ℂ)).congr_of_eventuallyEq (he x)).contDiffWithinAt⟩
  · exact fun x => contMDiffAt_iff.mpr ⟨continuous_subtypeVal.continuousAt,
      ((contDiffAt_id (𝕜 := ℝ)).congr_of_eventuallyEq (he x)).contDiffWithinAt⟩

omit [T2Space X] [SecondCountableTopology X] in
theorem inclusion_hol (A : ComplexGeometry.Atlas X) (O : Opens X) :
    (A.openAtlas O).Regular A (Subtype.val : O → X) :=
  Atlas.Lift.projection A O.isOpenEmbedding'.isLocalHomeomorph

abbrev lineOver (A : ComplexGeometry.Atlas X) (D : Weil.Divisor A.object) (O : Opens X) :=
  (line A D).data.pullObject (inclusion_hol A O)

def localBase (i : X) : Set O :=
  {x | x.val ∈ F.frames.W i ∧ x.val ∈ (h.coord i).source}

theorem localCover : ∀ x : O, ∃ i, x ∈ F.localBase h O i :=
  fun x => ⟨x.val,F.mem x.val,h.mem x.val⟩

def openCocycle :
    letI := (Atlas.open_pure h O).charted
    Flat.LineCocycle (E := H n) (F.localBase h O) := by
  let := h.charted
  let := (Atlas.open_pure h O).charted
  let L := F.frames.bundle h
  exact {
    isOpen := fun i => ((L.isOpen i).inter (h.coord i).open_source).preimage continuous_subtypeVal
    g := fun i j => L.g i j ∘ Subtype.val
    hol := fun i j => (L.hol i j).comp (inclusion_smooth h O).1.contMDiffOn
      (fun _ hx => ⟨hx.1.1,hx.2.1⟩)
    ne := fun i j x hx => L.ne i j x.val ⟨hx.1.1,hx.2.1⟩
    law := fun i j k x hx => L.law i j k x.val ⟨⟨hx.1.1.1,hx.1.2.1⟩,hx.2.1⟩ }

def localEquations :
    letI := (Atlas.open_pure h O).charted
    Equations (Shrink.inside O (supportOf A D)) (F.openCocycle h O) := by
  let := h.charted
  let := (Atlas.open_pure h O).charted
  let G := F.frames.equations h
  refine ⟨fun i => G.w i ∘ Subtype.val,fun i =>
    (G.hol i).comp (inclusion_smooth h O).1.contMDiffOn (fun _ hx => hx.1),
    fun i j x hx => G.equation i j x.val ⟨hx.1.1,hx.2.1⟩,
    fun i x hx => G.support i x.val hx.1,?_⟩
  intro i x hx hy hz
  apply G.nonzero i x.val hx.1 hy
  rw [← O.isOpenEmbedding'.map_nhds_eq x,eventually_map]
  exact hz

end WeilFrames
end DivisorNeighborhoods.Lecture
