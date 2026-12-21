module

public import Bridges.Normalized.RestrictSquare

/-!
# The Ueda class on the smaller surface of §3

Restrict every finite-order defining system to the open surface.
Conversely, any exact unitary defining equations there would also
define a flat neighborhood in the original surface.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set
open ANNS.ChapterIV.SmoothCurve
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600

attribute [local instance] SurfaceModel.paired SurfaceModel.manifold
local notation "I" => 𝓘(ℂ,ℂ × ℂ)
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {C : Set X}

private theorem compact_of_retraction (hr : SquareRetraction A C) : IsCompact C := by
  obtain ⟨_,_,_,hs,_,rfl⟩ := hr
  exact (SquareCurve.geometry ⟨hs.toEmbedding.embedding.toHomeomorph⟩).1

/-- The two defining conditions for class (γ) persist upon shrinking the surface. -/
theorem SquareRetraction.gamma_onOpen [T2Space X] (p : A.Pure 2) (hr : SquareRetraction A C)
    (V : TopologicalSpace.Opens X) (hV : C ⊆ V) :
    letI := p.charted
    letI := p.complex ∞
    InfiniteType C → ¬ FlatNeighborhood C →
    let q := Trace.OnOpen.pure 2 V
    letI := q.charted
    letI := q.complex ∞
    let D : Set V := Subtype.val ⁻¹' C
    InfiniteType D ∧ ¬ FlatNeighborhood D := by
  let := p.charted
  let := p.complex ∞
  intro hin hn
  let q := Trace.OnOpen.pure 2 V
  let := q.charted
  let := q.complex ∞
  let D : Set V := Subtype.val ⁻¹' C
  have hr' := hr.onOpen p V hV
  have hs : Smooth C := hr.smooth p
  have hs' : Smooth D := hr'.smooth q
  have hc' : IsCompact D := compact_of_retraction hr'
  obtain ⟨x,hx⟩ := (MarkedFiber.connected hr).nonempty
  let : Nonempty V := ⟨⟨x,hV hx⟩⟩
  let e : OpenPartialHomeomorph V X := V.isOpenEmbedding'.toOpenPartialHomeomorph _
  have hC : C ⊆ e.target := fun y hy => ⟨⟨y,hV hy⟩,mem_univ _,rfl⟩
  have he : ContMDiffOn I I ∞ e e.source := by
    intro y hy
    have hd : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ,H 2) ∞ e y := by
      refine contMDiffAt_iff.mpr ⟨e.continuousAt hy,?_⟩
      apply ContDiffAt.contDiffWithinAt
      apply contDiffAt_id.congr_of_eventuallyEq
      let c := chartAt (H 2) y
      filter_upwards [c.open_target.eventually_mem (c.map_source (mem_chart_source _ y))] with z hz
      exact c.right_inv hz
    exact ((SurfaceModel.toPair (e y)).comp y (hd.comp y
      (SurfaceModel.ofPair y))).contMDiffWithinAt
  have hi : ContMDiffOn I I ∞ e.symm e.target := by
    intro y hy
    have hd : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ,H 2) ∞ e.symm y := by
      refine contMDiffAt_iff.mpr ⟨e.symm.continuousAt hy,?_⟩
      apply ContDiffAt.contDiffWithinAt
      apply contDiffAt_id.congr_of_eventuallyEq
      let c := chartAt (H 2) y
      have hmem : y ∈ c.source := mem_chart_source _ y
      filter_upwards [c.open_target.eventually_mem (c.map_source hmem),
        (c.tendsto_symm hmem).eventually (e.open_target.eventually_mem hy)] with z hz hv
      change chartAt (H 2) (e (e.symm y)) (e (e.symm (c.symm z))) = z
      rw [e.right_inv hy,e.right_inv hv]
      exact c.right_inv hz
    exact ((SurfaceModel.toPair (e.symm y)).comp y (hd.comp y
      (SurfaceModel.ofPair y))).contMDiffWithinAt
  have hD : InfiniteType D := fun n =>
    MarkedFiber.pull_order e he hi (subset_univ D) (fun _ _ => Iff.rfl) (hin n)
  refine ⟨hD,fun hf => hn ?_⟩
  obtain ⟨J,Ω,B,ha⟩ := hD 0
  obtain ⟨K,_,Ψ,S,_,_,_,hb⟩ := (flatNeighborhood_iff_linearizes hs' hc' ha).mp hf
  apply MarkedFiber.flat_of_system hs
  refine MarkedFiber.pull_linear e.symm hi he hC (D := D) ?_
    ⟨K,Ψ,S,fun i j y hy => (hb i j y hy).symm⟩
  intro y hy
  change y ∈ C ↔ e (e.symm y) ∈ C
  rw [e.right_inv hy]

end DivisorNeighborhoods.Gamma
